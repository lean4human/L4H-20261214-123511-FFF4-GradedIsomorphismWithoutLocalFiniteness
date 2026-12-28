import Target
import Mathlib

/-
The polynomial lifts below replace comparisons of finite dimensions.
For a semisimple ring R, an endomorphism of R[X] fixing X and reducing
to the identity modulo X is surjective. Move primitive idempotents
using generators of minimal degree, then compare leading coefficients
in the resulting simple left ideals.

Deform the second grading by (1-X)^j, where j is the degree. Correct
the degree-one generators of the first grading over its base ring.
A lowest nonzero coefficient rules out any ambiguity of the lift,
so addition and multiplication give a map on the whole algebra.
At X=1 the resulting triangular map identifies the positive ideals.
Taking initial forms in both directions gives the graded isomorphism.
-/


noncomputable section
open Polynomial
namespace ConePath
variable {R : Type*} [Ring R]

lemma constantCoeff_C (x : R) : constantCoeff (C x) = x := by simp [constantCoeff_apply]

structure Tiny (e : R) : Prop where
  idem : e * e = e
  atom : IsAtom (Ideal.span {e})

lemma Tiny.nz {e : R} (he : Tiny e) : e ≠ 0 :=
  fun h => he.atom.1 (Ideal.span_singleton_eq_bot.mpr h)

lemma Tiny.rev {e x : R} (he : Tiny e) (h : x * e = x) (hx : x ≠ 0) :
    ∃ y, y * x = e := by
  have hs : Ideal.span {x} ≤ Ideal.span {e} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨_,h⟩)
  have ht : Ideal.span {x} = Ideal.span {e} :=
    hs.eq_or_lt.resolve_right (fun hl => hx (Ideal.span_singleton_eq_bot.mp (he.atom.2 _ hl)))
  exact Ideal.mem_span_singleton'.mp (ht.symm ▸ Ideal.subset_span (Set.mem_singleton _))

lemma Tiny.prod {e a b : R} (he : Tiny e) (ha : a * e = a) (hb : e * b = b)
    (han : a ≠ 0) (hbn : b ≠ 0) : a * b ≠ 0 := by
  obtain ⟨y,hy⟩ := he.rev ha han
  intro h
  apply hbn
  rw [← hb, ← hy, mul_assoc, h, mul_zero]

lemma cancelX {a b : R[X]} (h : X * a = X * b) : a = b := by
  ext n
  simpa only [coeff_X_mul] using congrArg (fun p : R[X] => p.coeff (n+1)) h

lemma splitX {p : R[X]} (h : constantCoeff p = 0) : X * p.divX = p := by
  simpa only [← constantCoeff_apply, h, map_zero, add_zero] using X_mul_divX_add p

lemma smaller {p : R[X]} (h : constantCoeff p = 0) (hp : p ≠ 0) :
    p.divX.natDegree < p.natDegree := by
  have : Nontrivial R := by
    by_contra! hR
    exact hp (Subsingleton.elim _ _)
  have hn : p.divX ≠ 0 := fun hz => hp (by rw [← splitX h,hz,mul_zero])
  have hh := natDegree_X_mul hn
  rw [splitX h] at hh
  omega

lemma cutX {p g : R[X]} (h : constantCoeff p = 0) (hp : p * g = p) :
    p.divX * g = p.divX := by
  apply cancelX
  rw [← mul_assoc, splitX h, hp]

lemma no_kernel {p g : R[X]} (hg : constantCoeff g = 0) (hp : p * g = p) : p = 0 := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_contra hne
    have h0 : constantCoeff p = 0 := by
      simpa only [map_mul,hg,mul_zero] using (congrArg constantCoeff hp).symm
    have hlt := smaller h0 hne
    rw [hn] at hlt
    have hd := ih _ hlt (cutX h0 hp) rfl
    exact hne (by rw [← splitX h0,hd,mul_zero])

structure Link (e : R) (g : R[X]) where
  w : R[X]
  u : R[X]
  ew : C e * w = w
  ue : u * C e = u
  wu : w * u = C e
  uw : u * w = g
  cw : constantCoeff w = e
  cu : constantCoeff u = e

lemma Tiny.link {e : R} {g : R[X]} (he : Tiny e) (hg : g * g = g)
    (hc : constantCoeff g = e) : Nonempty (Link e g) := by
  classical
  have hgn : g ≠ 0 := fun h => he.nz (by rw [←hc,h,map_zero])
  have hex : ∃ n, ∃ p : R[X], p * g = p ∧ p ≠ 0 ∧ p.natDegree = n :=
    ⟨_,g,hg,hgn,rfl⟩
  obtain ⟨p,hp,hpn,hpd⟩ := Nat.find_spec hex
  have hmin (z : R[X]) (hz : z * g = z) (hzn : z ≠ 0) : p.natDegree ≤ z.natDegree :=
    hpd.le.trans (Nat.find_min' hex ⟨_,hz,hzn,rfl⟩)
  have h0 : constantCoeff p ≠ 0 := by
    intro h
    have hdn : p.divX ≠ 0 := fun hd => hpn (by rw [← splitX h,hd,mul_zero])
    exact (smaller h hpn).not_ge (hmin _ (cutX h hp) hdn)
  obtain ⟨a,ha⟩ := he.rev (by rw [←hc, ← map_mul,hp] : constantCoeff p * e = constantCoeff p) h0
  let w := C (e*a) * p
  have hw : w * g = w := by unfold w; rw [mul_assoc,hp]
  have hw0 : constantCoeff w = e := by unfold w; rw [map_mul,constantCoeff_C,mul_assoc,ha,he.idem]
  have hew : C e * w = w := by unfold w; rw [←mul_assoc,←map_mul,←mul_assoc,he.idem]
  have hall (z : R[X]) (hz : z*g=z) : ∃ q, z = q*w := by
    induction hn : z.natDegree using Nat.strong_induction_on generalizing z with
    | h n ih =>
      by_cases hz0 : z = 0
      · exact ⟨0,by rw [zero_mul,hz0]⟩
      let b := constantCoeff z
      let y := z - C b * w
      have hy : y*g=y := by unfold y; rw [sub_mul,hz,mul_assoc,hw]
      have hy0 : constantCoeff y = 0 := by
        have hb : b*e=b := by unfold b; rw [←hc,←map_mul,hz]
        unfold y; rw [map_sub,map_mul,constantCoeff_C,hw0,hb]; exact sub_self _
      by_cases hyz : y = 0
      · exact ⟨C b,sub_eq_zero.mp hyz⟩
      have hd : y.natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le hn.le
        ((natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans
          ((hmin z hz hz0).trans hn.le))))
      obtain ⟨q,hq⟩ := ih _ ((smaller hy0 hyz).trans_le hd) _ (cutX hy0 hy) rfl
      refine ⟨X*q+C b,?_⟩
      rw [add_mul,mul_assoc,←hq,splitX hy0]
      exact (sub_add_cancel z (C b*w)).symm
  obtain ⟨q,hq⟩ := hall g hg
  let u := q * C e
  have huw : u * w = g := by unfold u; rw [mul_assoc,hew,←hq]
  have hue : u * C e = u := by unfold u; rw [mul_assoc,← map_mul,he.idem]
  have hu0 : constantCoeff u = e := by
    have hu := congrArg constantCoeff hue
    rw [map_mul,constantCoeff_C] at hu
    have hh := congrArg constantCoeff huw
    rw [map_mul,hw0,hu,hc] at hh
    exact hh
  have hwu : w * u = C e := by
    symm
    apply sub_eq_zero.mp
    apply no_kernel (g := C e - w * u)
      (by rw [map_sub,map_mul,constantCoeff_C,hu0,hw0,he.idem,sub_self])
    have hd : (C e - w * u) * w = 0 := by rw [sub_mul,hew,mul_assoc,huw,hw,sub_self]
    rw [mul_sub,←mul_assoc (C e - w * u) w u,hd,zero_mul,sub_zero,sub_mul,mul_assoc,hue,←map_mul,he.idem]
  exact ⟨⟨w,u,hew,hue,hwu,huw,hw0,hu0⟩⟩
end ConePath
end

noncomputable section
open Polynomial
namespace ConePath
variable {R : Type*} [Ring R]

lemma tiny_induct [IsSemisimpleRing R] (P : R → Prop)
    (h0 : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hm : ∀ r x, P x → P (r*x)) (ht : ∀ e, Tiny e → P e) (x : R) : P x := by
  let I : Ideal R := {
    carrier := {a | P a}
    zero_mem' := h0
    add_mem' := fun hx hy => ha _ _ hx hy
    smul_mem' := fun r _ hx => hm r _ hx }
  have hi : (⊤ : Ideal R) ≤ I := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top R R]
    apply sSup_le
    intro J hJ
    have hj := isSimpleModule_iff_isAtom.mp (show IsSimpleModule R J from hJ)
    obtain ⟨e,he,heJ⟩ := IsSemisimpleRing.ideal_eq_span_idempotent J
    rw [heJ] at hj ⊢
    exact (Ideal.span_singleton_le_iff_mem I).mpr (ht _ ⟨he,hj⟩)
  exact hi (show x ∈ (⊤ : Ideal R) from trivial)

variable (σ : R →+* R[X]) (hσ : ∀ x, constantCoeff (σ x) = x)

include hσ in
lemma straighten {e f : R} (he : Tiny e) (hf : Tiny f)
    (l : Link e (σ e)) (r : Link f (σ f)) (x : R)
    (hex : e * x = x) (hxf : x * f = x) :
    l.w * σ x * r.u = C x := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨y,hy⟩ := hf.rev hxf hx
  let a := r.w * σ y * l.u
  let b := l.w * σ x * r.u
  have hab : a * b = C f := by
    unfold a b
    rw [← mul_assoc,← mul_assoc, mul_assoc (r.w * σ y),l.uw,
        mul_assoc (r.w * σ y),← map_mul,hex,mul_assoc r.w,←map_mul,hy]
    conv_lhs => lhs; rhs; rw [← r.uw]
    rw [←mul_assoc,r.wu,r.ew,r.wu]
  have habn : a * b ≠ 0 := by rw [hab]; exact C_ne_zero.mpr hf.nz
  have ha : a * C e = a := by unfold a; rw [mul_assoc,l.ue]
  have hb : C e * b = b := by unfold b; rw [←mul_assoc,←mul_assoc,l.ew]
  have hla : a.leadingCoeff * e = a.leadingCoeff := by
    simpa only [coeff_mul_C,coeff_natDegree] using
      congrArg (fun p : R[X] => coeff p a.natDegree) ha
  have hlb : e * b.leadingCoeff = b.leadingCoeff := by
    simpa only [coeff_C_mul,coeff_natDegree] using
      congrArg (fun p : R[X] => coeff p b.natDegree) hb
  have hd := natDegree_mul' (he.prod hla hlb
    (leadingCoeff_ne_zero.mpr (left_ne_zero_of_mul habn))
    (leadingCoeff_ne_zero.mpr (right_ne_zero_of_mul habn)))
  rw [hab,natDegree_C] at hd
  have hb0 : constantCoeff b = x := by
    unfold b
    rw [map_mul,map_mul,l.cw,hσ,r.cu,hex,hxf]
  have hh := eq_C_of_natDegree_eq_zero (p := b) (by omega)
  rw [←constantCoeff_apply,hb0] at hh
  exact hh

include hσ in
lemma link_image {e f : R} (he : Tiny e) (hf : Tiny f)
    (l : Link e (σ e)) (r : Link f (σ f)) (x : R) :
    l.u * C x * r.w = σ (e * x * f) := by
  have h := straighten σ hσ he hf l r (e*x*f)
    (by rw [←mul_assoc,←mul_assoc,he.idem]) (by rw [mul_assoc,hf.idem])
  have h1 : σ e * σ (e*x*f) = σ (e*x*f) := by rw [←map_mul,←mul_assoc,←mul_assoc,he.idem]
  have h2 : σ (e*x*f) * σ f = σ (e*x*f) := by rw [←map_mul,mul_assoc,hf.idem]
  have hl := congrArg (fun z => l.u * z * r.w) h
  rw [←mul_assoc l.u,←mul_assoc l.u,l.uw,h1,mul_assoc,r.uw,h2,
    map_mul C,map_mul C,←mul_assoc,←mul_assoc,l.ue,mul_assoc (l.u * C x),r.ew] at hl
  exact hl.symm

include hσ in
lemma poly_surj [IsSemisimpleRing R] (F : R[X] →+* R[X])
    (hf : ∀ x, F (C x) = σ x) (hx : F X = X) :
    Function.Surjective F := by
  have corner (e f : R) (he : Tiny e) (hg : Tiny f) (p : R[X]) :
      σ e * p * σ f ∈ F.range := by
    obtain ⟨l⟩ := he.link (by rw [←map_mul,he.idem] : σ e * σ e = σ e) (hσ e)
    obtain ⟨r⟩ := hg.link (by rw [←map_mul,hg.idem] : σ f * σ f = σ f) (hσ f)
    have allPoly (q : R[X]) : l.u * q * r.w ∈ F.range := by
      induction q using Polynomial.induction_on' with
      | add a b ha hb =>
        rw [mul_add,add_mul]
        exact F.range.add_mem ha hb
      | monomial n a =>
        refine ⟨C (e*a*f) * X^n, ?_⟩
        rw [map_mul,map_pow,hf,hx,←link_image σ hσ he hg l r a, mul_assoc,
          ← ((commute_X r.w).pow_left n).eq, ←mul_assoc, mul_assoc l.u,
          C_mul_X_pow_eq_monomial]
    have h := allPoly (l.w * p * r.u)
    rwa [←mul_assoc,←mul_assoc,l.uw,mul_assoc,r.uw] at h
  have right (e : R) (he : Tiny e) (y : R) : ∀ p, σ e * p * σ y ∈ F.range := by
    apply tiny_induct (fun a => ∀ p, σ e * p * σ a ∈ F.range) _ _ _ _ y
    · intro p; simp
    · intro a b ha hb p
      rw [map_add,mul_add]
      exact F.range.add_mem (ha p) (hb p)
    · intro a b hb p
      rw [map_mul,←mul_assoc,mul_assoc (σ e)]
      exact hb _
    · exact fun f h => corner e f he h
  have all (x : R) : ∀ p, σ x * p ∈ F.range := by
    apply tiny_induct (fun a => ∀ p, σ a * p ∈ F.range) _ _ _ _ x
    · intro p; simp
    · intro a b ha hb p
      rw [map_add,add_mul]
      exact F.range.add_mem (ha p) (hb p)
    · intro a b hb p
      rw [map_mul,mul_assoc]
      exact F.range.mul_mem (show σ a ∈ F.range from ⟨C a,hf a⟩) (hb p)
    · intro e he p
      simpa only [map_one,mul_one] using right e he 1 p
  intro p
  have h : p ∈ F.range := by simpa only [map_one,one_mul] using all 1 p
  exact h

end ConePath
end


noncomputable section
open DirectSum
namespace ConePath
variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {g : ℤ → Submodule k A} [GradedAlgebra g]

structure Std (g : ℤ → Submodule k A) : Prop where
  nn : ∀ i < 0, g i = ⊥
  gen : Algebra.adjoin k ((g 0 : Set A) ∪ (g 1 : Set A)) = ⊤

abbrev part (g : ℤ → Submodule k A) [GradedAlgebra g] (n : ℤ) := GradedAlgebra.proj g n

lemma piece {x : A} {i : ℤ} (h : x ∈ g i) : part g i x = x :=
  decompose_of_mem_same _ h

lemma other {x : A} {i j : ℤ} (h : x ∈ g i) (ne : i ≠ j) : part g j x = 0 :=
  decompose_of_mem_ne _ h ne

lemma belongs (g : ℤ → Submodule k A) [GradedAlgebra g] (i : ℤ) (x : A) :
    part g i x ∈ g i := (decompose g x i).2

lemma scalar0 (g : ℤ → Submodule k A) [GradedAlgebra g] (r : k) :
    algebraMap k A r ∈ g 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (g 0).smul_mem _ SetLike.GradedOne.one_mem

lemma pieces (g : ℤ → Submodule k A) [GradedAlgebra g] (P : A → Prop)
    (h0 : P 0) (ha : ∀ a b, P a → P b → P (a+b)) (x : A)
    (hh : ∀ i, part g i x ≠ 0 → P (part g i x)) : P x := by
  classical
  have h := Finset.sum_induction (s := (decompose g x).support)
    (fun i => (decompose g x i : A)) P ha h0
    (fun i hi => hh i ((GradedAlgebra.mem_support_iff g x i).mp hi))
  rwa [sum_support_decompose] at h

lemma piece_ext {x : A} (h : ∀ i, part g i x = 0) : x = 0 :=
  pieces g (· = 0) rfl (by intros; simp_all) x (fun i hi => (hi (h i)).elim)

lemma Std.homogeneous (s : Std g) (P : ℤ → A → Prop)
    (hz : ∀ i, P i 0)
    (ha : ∀ i a b, P i a → P i b → P i (a+b))
    (hm : ∀ i j a b, P i a → P j b → P (i+j) (a*b))
    (h0 : ∀ a ∈ g 0, P 0 a) (h1 : ∀ a ∈ g 1, P 1 a)
    (i : ℤ) (x : A) (hx : x ∈ g i) : P i x := by
  let Q (z : A) := ∀ n, P n (part g n z)
  have hom (j : ℤ) (z : A) (hzj : z ∈ g j) (hp : P j z) : Q z := by
    intro n
    by_cases hn : j = n
    · subst n; rwa [piece hzj]
    rw [other hzj hn]
    exact hz _
  have add (a b : A) (h : Q a) (h' : Q b) : Q (a+b) := by
    intro n
    rw [map_add]
    exact ha _ _ _ (h n) (h' n)
  have hzero : Q 0 := by intro n; rw [map_zero]; exact hz _
  have mul (a b : A) (h : Q a) (h' : Q b) : Q (a*b) := by
    refine pieces g (fun z => Q (z*b)) (by rw [zero_mul]; exact hzero)
      (fun z z' p q => by rw [add_mul]; exact add _ _ p q) a (fun j _ => ?_)
    refine pieces g (fun z => Q (part g j a*z)) (by rw [mul_zero]; exact hzero)
      (fun z z' p q => by rw [mul_add]; exact add _ _ p q) b (fun l _ => ?_)
    exact hom (j+l) _ (SetLike.GradedMul.mul_mem (belongs g j a) (belongs g l b))
      (hm _ _ _ _ (h j) (h' l))
  have hx' : x ∈ Algebra.adjoin k ((g 0 : Set A) ∪ (g 1 : Set A)) := by rw [s.gen]; trivial
  have hq : Q x := by
    apply Algebra.adjoin_induction (p := fun x _ => Q x) _ _ _ _ hx'
    · rintro a (h|h)
      · exact hom _ a h (h0 _ h)
      · exact hom _ a h (h1 _ h)
    · intro r; exact hom _ _ (scalar0 g r) (h0 _ (scalar0 g r))
    · exact fun a b _ _ => add a b
    · exact fun a b _ _ => mul a b
  simpa only [piece hx] using hq i

def Floor (g : ℤ → Submodule k A) [GradedAlgebra g] (n : ℤ) (a : A) : Prop :=
  ∀ i, i < n → part g i a = 0
def Cap (g : ℤ → Submodule k A) [GradedAlgebra g] (n : ℤ) (a : A) : Prop :=
  ∀ i, n < i → part g i a = 0

variable {a b : A} {i j : ℤ}
lemma Floor.zero : Floor g i 0 := fun _ _ => map_zero _
lemma Cap.zero : Cap g i 0 := fun _ _ => map_zero _
lemma Floor.add (ha : Floor g i a) (hb : Floor g i b) : Floor g i (a+b) := by
  intro n hn; rw [map_add,ha n hn,hb n hn,add_zero]
lemma Cap.add (ha : Cap g i a) (hb : Cap g i b) : Cap g i (a+b) := by
  intro n hn; rw [map_add,ha n hn,hb n hn,add_zero]
lemma Floor.sub (ha : Floor g i a) (hb : Floor g i b) : Floor g i (a-b) := by
  intro n hn; rw [map_sub,ha n hn,hb n hn,sub_zero]
lemma Cap.sub (ha : Cap g i a) (hb : Cap g i b) : Cap g i (a-b) := by
  intro n hn; rw [map_sub,ha n hn,hb n hn,sub_zero]
lemma Floor.hom (h : a ∈ g i) : Floor g i a := fun _ hn => other h hn.ne'
lemma Cap.hom (h : a ∈ g i) : Cap g i a := fun _ hn => other h hn.ne
lemma Std.base (s : Std g) (x : A) : Floor g 0 x := by
  intro n hn
  have h := belongs g n x
  rwa [s.nn n hn,Submodule.mem_bot] at h
lemma Floor.weak (h : Floor g i a) (hji : j ≤ i) : Floor g j a :=
  fun n hn => h n (hn.trans_le hji)
lemma Cap.weak (h : Cap g i a) (hij : i ≤ j) : Cap g j a :=
  fun n hn => h n (hij.trans_lt hn)
lemma Floor.mul (ha : Floor g i a) (hb : Floor g j b) : Floor g (i+j) (a*b) := by
  refine pieces g (fun z => Floor g (i+j) (z*b)) (by rw [zero_mul]; exact Floor.zero)
    (fun _ _ x y => by rw [add_mul]; exact x.add y) a (fun u hu => ?_)
  refine pieces g (fun z => Floor g (i+j) (part g u a*z)) (by rw [mul_zero]; exact Floor.zero)
    (fun _ _ x y => by rw [mul_add]; exact x.add y) b (fun v hv => ?_)
  exact (Floor.hom (SetLike.GradedMul.mul_mem (belongs g u a) (belongs g v b))).weak
    (add_le_add (le_of_not_gt (fun h => hu (ha u h))) (le_of_not_gt (fun h => hv (hb v h))))
lemma Cap.mul (ha : Cap g i a) (hb : Cap g j b) : Cap g (i+j) (a*b) := by
  refine pieces g (fun z => Cap g (i+j) (z*b)) (by rw [zero_mul]; exact Cap.zero)
    (fun _ _ x y => by rw [add_mul]; exact x.add y) a (fun u hu => ?_)
  refine pieces g (fun z => Cap g (i+j) (part g u a*z)) (by rw [mul_zero]; exact Cap.zero)
    (fun _ _ x y => by rw [mul_add]; exact x.add y) b (fun v hv => ?_)
  exact (Cap.hom (SetLike.GradedMul.mul_mem (belongs g u a) (belongs g v b))).weak
    (add_le_add (le_of_not_gt (fun h => hu (ha u h))) (le_of_not_gt (fun h => hv (hb v h))))

lemma Floor.rest (h : Floor g i a) : Floor g (i+1) (a - part g i a) := by
  intro n hn
  rw [map_sub]
  by_cases he : i = n
  · subst n; rw [piece (belongs g _ _),sub_self]
  rw [other (belongs g i a) he,h n (by omega),sub_zero]
lemma Cap.rest (h : Cap g i a) : Cap g (i-1) (a - part g i a) := by
  intro n hn
  rw [map_sub]
  by_cases he : i = n
  · subst n; rw [piece (belongs g _ _),sub_self]
  rw [other (belongs g i a) he,h n (by omega),sub_zero]

lemma Floor.first (ha : Floor g i a) (hb : Floor g j b) :
    part g (i+j) (a*b) = part g i a * part g j b := by
  have h := ha.rest.mul hb
  have l := (Floor.hom (belongs g i a)).mul hb.rest
  have h1 := h (i+j) (by omega)
  have h2 := l (i+j) (by omega)
  rw [sub_mul,map_sub,sub_eq_zero] at h1
  rw [mul_sub,map_sub,sub_eq_zero,piece
    (SetLike.GradedMul.mul_mem (belongs g i a) (belongs g j b))] at h2
  exact h1.trans h2
end ConePath
end

noncomputable section
open DirectSum
namespace ConePath
variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {g : ℤ → Submodule k A} [GradedAlgebra g]

variable {B : Type*} [Ring B]

lemma assemble (g : ℤ → Submodule k A) [GradedAlgebra g] (P : ℤ → A → B → Prop)
    (total : ∀ i x, x ∈ g i → ∃ y, P i x y)
    (unique : ∀ i x y z, P i x y → P i x z → y = z)
    (h0 : ∀ i, P i 0 0) (h1 : P 0 1 1)
    (ha : ∀ i x y u v, P i x u → P i y v → P i (x+y) (u+v))
    (hm : ∀ i j x y u v, P i x u → P j y v → P (i+j) (x*y) (u*v)) :
    ∃ f : A →+* B, ∀ i x, x ∈ g i → P i x (f x) := by
  choose t ht using fun i (x : g i) => total i x x.2
  let l (i : ℤ) : g i →+ B := {
    toFun := t i
    map_zero' := unique _ _ _ _ (ht i 0) (h0 i)
    map_add' := fun a b => unique _ _ _ _ (ht i (a+b))
      (ha _ _ _ _ _ (ht i a) (ht i b)) }
  have hone : l 0 ⟨1,SetLike.GradedOne.one_mem⟩ = 1 :=
    unique 0 1 (t 0 ⟨1,SetLike.GradedOne.one_mem⟩) 1 (ht 0 ⟨1,SetLike.GradedOne.one_mem⟩) h1
  have hmul {i j : ℤ} (a : g i) (b : g j) :
      l (i+j) ⟨(a:A)*(b:A),SetLike.GradedMul.mul_mem a.2 b.2⟩ = l i a * l j b :=
    unique _ _ _ _ (ht (i+j) ⟨(a:A)*(b:A),SetLike.GradedMul.mul_mem a.2 b.2⟩) (hm _ _ _ _ _ _ (ht i a) (ht j b))
  refine ⟨(toSemiring l hone @hmul).comp (decomposeRingEquiv g).toRingHom, ?_⟩
  intro i x hx
  change P i x (toSemiring l hone @hmul (decompose g x))
  rw [decompose_of_mem g hx,toSemiring_of]
  exact ht i ⟨x,hx⟩

def sub0 (g : ℤ → Submodule k A) [GradedAlgebra g] : g 0 →+* A where
  toFun a := a.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def Std.drop (s : Std g) : A →+* g 0 where
  toFun a := ⟨part g 0 a, belongs _ _ _⟩
  map_one' := Subtype.ext (piece (SetLike.GradedOne.one_mem : (1:A) ∈ g 0))
  map_mul' a b := Subtype.ext ((s.base a).first (s.base b))
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

lemma Std.zero_inj [Algebra k B] {g' : ℤ → Submodule k B} [GradedAlgebra g']
    [IsSemisimpleRing (g' 0)] (s : Std g) (u : B ≃+* A)
    (b : B) (hb : b ∈ g' 0) (hz : part g 0 (u b) = 0) : b = 0 := by
  let f := s.drop.comp (u.toRingHom.comp (sub0 g'))
  let c : g' 0 := ⟨b,hb⟩
  have hc : c ∈ RingHom.ker f := RingHom.mem_ker.mpr (Subtype.ext hz)
  obtain ⟨e,he,hd⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (RingHom.ker f)
  have hem : e ∈ RingHom.ker f := hd.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have he0 : part g 0 (u (e:B)) = 0 :=
    congrArg Subtype.val (RingHom.mem_ker.mp hem)
  have h1 := (s.base (u (e:B))).rest
  rw [he0,sub_zero] at h1
  have hei : u (e:B) * u (e:B) = u (e:B) := by
    rw [←map_mul]
    exact congrArg u (congrArg Subtype.val he)
  have ever (n : ℕ) : Floor g n (u (e:B)) := by
    induction n with
    | zero => simpa only [Nat.cast_zero] using s.base (u (e:B))
    | succ n ih =>
      have hh := ih.mul h1
      rw [hei] at hh
      rw [Nat.cast_succ]
      exact hh
  have hez : u (e:B) = 0 := by
    apply piece_ext (g := g)
    exact fun i => ever (i.toNat+1) i (by omega)
  have hzero : e = 0 := Subtype.ext (u.injective (hez.trans (map_zero _).symm))
  rw [hd,Ideal.span_singleton_eq_bot.mpr hzero,Ideal.mem_bot] at hc
  exact congrArg Subtype.val hc

lemma Std.filtered [Algebra k B] {g' : ℤ → Submodule k B} [GradedAlgebra g']
    (s : Std g) (t : Std g') (u : A →+* B)
    (h : ∀ a ∈ g 1, part g' 0 (u a) = 0) (i : ℤ) (a : A) (ha : Floor g i a) :
    Floor g' i (u a) := by
  have h1 (x : A) (hx : x ∈ g 1) : Floor g' 1 (u x) := by
    have hh := (t.base (u x)).rest
    rw [h x hx,sub_zero] at hh
    exact hh
  have hh := s.homogeneous (fun n x => Floor g' n (u x))
    (fun i => by rw [map_zero]; exact Floor.zero)
    (fun i a b h1 h2 => by rw [map_add]; exact h1.add h2)
    (fun i j a b h1 h2 => by rw [map_mul]; exact h1.mul h2)
    (fun _ _ => t.base _) h1
  refine pieces g (fun z => Floor g' i (u z)) (by rw [map_zero]; exact Floor.zero)
    (fun _ _ x y => by rw [map_add]; exact x.add y) a ?_
  intro j hj
  exact (hh j _ (belongs g j a)).weak (le_of_not_gt (fun h' => hj (ha j h')))
end ConePath
end

noncomputable section
open DirectSum
namespace ConePath
variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {g : ℤ → Submodule k A} [GradedAlgebra g]

open Polynomial
variable {B : Type*} [Ring B] [Algebra k B] {h : ℤ → Submodule k B} [GradedAlgebra h]

def atOne {R : Type*} [Ring R] : R[X] →+* R :=
  eval₂RingHom' (RingHom.id R) 1 (fun _ => Commute.one_right _)

lemma oneC {R : Type*} [Ring R] (x : R) : atOne (C x) = x := by
  unfold atOne; rw [eval₂RingHom'_apply, eval₂_C]; rfl

lemma oneX {R : Type*} [Ring R] : atOne (X : R[X]) = 1 := by
  unfold atOne; rw [eval₂RingHom'_apply, eval₂_X]

lemma cX {R : Type*} [Ring R] : constantCoeff (X : R[X]) = 0 := by
  rw [constantCoeff_apply,coeff_X_zero]

omit [Algebra k A] in
lemma path (t : Std h) (u : A ≃+* B) :
    ∃ α : A[X] →+* A[X], α X = X ∧
      (∀ p, constantCoeff (α p) = constantCoeff p) ∧
      (∀ p, atOne (α p) = u.symm (part h 0 (u (atOne p)))) := by
  let P (i : ℤ) (x : B) (p : A[X]) :=
    x ∈ h i ∧ p = C (u.symm x) * (1-X)^i.toNat
  have ex : ∃ f : B →+* A[X], ∀ i x, x ∈ h i → P i x (f x) := by
    apply assemble h P
    · exact fun _ _ hx => ⟨_,hx,rfl⟩
    · exact fun _ _ _ _ hx hy => hx.2.trans hy.2.symm
    · intro i; exact ⟨(h i).zero_mem, by rw [map_zero,map_zero,zero_mul]⟩
    · exact ⟨SetLike.GradedOne.one_mem,by simp⟩
    · intro i x y p q hp hq
      exact ⟨(h i).add_mem hp.1 hq.1,by rw [hp.2,hq.2,map_add,map_add,add_mul]⟩
    · intro i j x y p q hp hq
      refine ⟨SetLike.GradedMul.mul_mem hp.1 hq.1, ?_⟩
      rw [hp.2,hq.2,map_mul,map_mul]
      by_cases hi : i < 0
      · have hz := hp.1
        rw [t.nn i hi,Submodule.mem_bot] at hz
        simp [hz]
      by_cases hj : j < 0
      · have hz := hq.1
        rw [t.nn j hj,Submodule.mem_bot] at hz
        simp [hz]
      have comm : Commute ((1-X:A[X])^i.toNat) (C (u.symm y)) :=
        ((Commute.one_left _).sub_left (commute_X _)).pow_left _
      rw [show (i+j).toNat = i.toNat + j.toNat by omega,pow_add,
        mul_assoc,←mul_assoc ((1-X:A[X])^i.toNat),comm.eq,mul_assoc,mul_assoc]
  obtain ⟨f,hf⟩ := ex
  let α := eval₂RingHom' (f.comp u.toRingHom) X (fun z => (commute_X _).symm)
  have ax : α X = X := by unfold α; rw [eval₂RingHom'_apply,eval₂_X]
  have ac (x : A) : α (C x) = f (u x) := by
    unfold α; rw [eval₂RingHom'_apply,eval₂_C]; rfl
  have hc (b : B) : constantCoeff (f b) = u.symm b ∧ atOne (f b) = u.symm (part h 0 b) := by
    refine Decomposition.inductionOn h (motive := fun b =>
      constantCoeff (f b) = u.symm b ∧ atOne (f b) = u.symm (part h 0 b)) ?_ ?_ ?_ b
    · simp only [map_zero,and_self]
    · intro i x
      rw [(hf i x x.2).2,map_mul,constantCoeff_C,map_pow,map_sub,map_one,cX,
        sub_zero,one_pow,mul_one,map_mul,oneC,map_pow,map_sub,map_one,oneX,sub_self]
      refine ⟨rfl,?_⟩
      rcases lt_trichotomy i 0 with hi|hi|hi
      · have hz : (x:B) = 0 := by simpa using ((t.nn i hi).le x.2 : (x:B) ∈ (⊥ : Submodule k B))
        simp [hz]
      · subst i; rw [piece x.2]; simp
      · rw [other x.2 hi.ne',zero_pow (by omega : i.toNat ≠ 0),mul_zero,map_zero]
    · intro a b ha hb
      simp only [map_add,ha.1,ha.2,hb.1,hb.2,and_self]
  have hp (p : A[X]) : constantCoeff (α p) = constantCoeff p ∧
      atOne (α p) = u.symm (part h 0 (u (atOne p))) := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add,ha.1,ha.2,hb.1,hb.2,and_self]
    | monomial n a =>
      rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,ac,ax]
      constructor
      · rw [map_mul,map_mul,(hc _).1,u.symm_apply_apply,constantCoeff_C]
      · rw [map_mul,map_pow,oneX,one_pow,mul_one,(hc _).2,map_mul,oneC,map_pow,oneX,
          one_pow,mul_one]
  exact ⟨α,ax,fun p => (hp p).1,fun p => (hp p).2⟩

lemma map_coeff {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (p : R[X]) (n : ℕ) :
    coeff (mapRingHom f p) n = f (p.coeff n) := coeff_map f n

lemma Std.center [IsSemisimpleRing (g 0)] (s : Std g) (α : A[X] →+* A[X])
    (ax : α X = X) (ac : ∀ p, constantCoeff (α p) = constantCoeff p)
    (x : A) : ∃ q : A[X], (∀ n, q.coeff n ∈ g 0) ∧
      ∀ n, Floor g 1 ((α (C x - q)).coeff n) := by
  let F := (mapRingHom s.drop).comp (α.comp (mapRingHom (sub0 g)))
  have hz (z : g 0) : constantCoeff (F (C z)) = z := by
    change constantCoeff (mapRingHom s.drop (α (Polynomial.map (sub0 g) (C z)))) = z
    rw [map_C,constantCoeff_apply,map_coeff,←constantCoeff_apply,ac,constantCoeff_C]
    exact Subtype.ext (piece z.2)
  have hx : F X = X := by
    change Polynomial.map s.drop (α (Polynomial.map (sub0 g) X)) = X
    rw [map_X,ax,map_X]
  obtain ⟨r,hr⟩ := poly_surj (F.comp C) hz F (fun _ => rfl) hx (mapRingHom s.drop (α (C x)))
  let q := mapRingHom (sub0 g) r
  refine ⟨q, fun n => ?_, ?_⟩
  · unfold q; rw [map_coeff]; exact (r.coeff n).2
  intro n
  change mapRingHom s.drop (α q) = _ at hr
  have h0 := congrArg (fun p => p.coeff n) hr
  rw [map_coeff,map_coeff] at h0
  have hf : part g 0 ((α (C x-q)).coeff n) = 0 := by
    rw [map_sub,coeff_sub,map_sub,sub_eq_zero]
    exact congrArg Subtype.val h0.symm
  have H := (s.base ((α (C x-q)).coeff n)).rest
  rw [hf,sub_zero] at H
  exact H
end ConePath
end

noncomputable section
open DirectSum
namespace ConePath
variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {g : ℤ → Submodule k A} [GradedAlgebra g]

open Polynomial
variable {α : A[X] →+* A[X]} {i j : ℤ} {p q : A[X]} {x y : A}

def Upper (g : ℤ → Submodule k A) [GradedAlgebra g] (i : ℤ) (p : A[X]) :=
  ∀ n, Cap g i (p.coeff n)
def Lower (g : ℤ → Submodule k A) [GradedAlgebra g] (i : ℤ) (p : A[X]) :=
  ∀ n, Floor g i (p.coeff n)

lemma Upper.zero : Upper g i 0 := by intro n; rw [coeff_zero]; exact Cap.zero
lemma Lower.zero : Lower g i 0 := by intro n; rw [coeff_zero]; exact Floor.zero

lemma Upper.add (a : Upper g i p) (b : Upper g i q) : Upper g i (p+q) := by
  intro n; rw [coeff_add]; exact (a n).add (b n)
lemma Lower.add (a : Lower g i p) (b : Lower g i q) : Lower g i (p+q) := by
  intro n; rw [coeff_add]; exact (a n).add (b n)
lemma Upper.sub (a : Upper g i p) (b : Upper g i q) : Upper g i (p-q) := by
  intro n; rw [coeff_sub]; exact (a n).sub (b n)
lemma Lower.sub (a : Lower g i p) (b : Lower g i q) : Lower g i (p-q) := by
  intro n; rw [coeff_sub]; exact (a n).sub (b n)
lemma Upper.mul (a : Upper g i p) (b : Upper g j q) : Upper g (i+j) (p*q) := by
  intro n
  rw [coeff_mul]
  refine Finset.sum_induction _ _ (fun _ _ x y => x.add y) Cap.zero ?_
  intro w hw
  exact (a w.1).mul (b w.2)
lemma Lower.mul (a : Lower g i p) (b : Lower g j q) : Lower g (i+j) (p*q) := by
  intro n
  rw [coeff_mul]
  refine Finset.sum_induction _ _ (fun _ _ x y => x.add y) Floor.zero ?_
  intro w hw
  exact (a w.1).mul (b w.2)
lemma Upper.hom (h : x ∈ g i) : Upper g i (C x) := by
  intro n; rw [coeff_C]; split
  · exact Cap.hom h
  · exact Cap.zero

lemma Upper.evaluate (h : Upper g i p) : Cap g i (atOne p) := by
  have he : atOne p = ∑ n ∈ p.support, p.coeff n := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    simp only [map_sum,map_mul,map_pow,oneX,oneC,one_pow,mul_one]
  rw [he]
  exact Finset.sum_induction _ _ (fun _ _ a b => a.add b) Cap.zero (fun n _ => h n)
lemma Lower.evaluate (h : Lower g i p) : Floor g i (atOne p) := by
  have he : atOne p = ∑ n ∈ p.support, p.coeff n := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    simp only [map_sum,map_mul,map_pow,oneX,oneC,one_pow,mul_one]
  rw [he]
  exact Finset.sum_induction _ _ (fun _ _ a b => a.add b) Floor.zero (fun n _ => h n)

lemma separated (ax : α X = X) (ac : ∀ p, constantCoeff (α p) = constantCoeff p)
    (hp : Upper g (i-1) p) (hq : Lower g i (α p)) : p = 0 := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_contra hne
    have hz : constantCoeff p = 0 := by
      apply piece_ext (g := g)
      intro j
      by_cases hj : j < i
      · rw [←ac p,constantCoeff_apply]
        exact hq 0 j hj
      rw [constantCoeff_apply]
      exact hp 0 j (by omega)
    have hp' : Upper g (i-1) p.divX := by intro m; rw [coeff_divX]; exact hp _
    have hq' : Lower g i (α p.divX) := by
      intro m
      have hh := hq (m+1)
      have hh' : α p = X * α p.divX := by rw [←ax,←map_mul,splitX hz]
      rwa [hh',coeff_X_mul] at hh
    have hd := smaller hz hne
    rw [hn] at hd
    have hs := ih _ hd hp' hq' rfl
    exact hne (by rw [←splitX hz,hs,mul_zero])

structure Good (g : ℤ → Submodule k A) [GradedAlgebra g]
    (α : A[X] →+* A[X]) (i : ℤ) (x : A) (p : A[X]) : Prop where
  hom : x ∈ g i
  high : Upper g (i-1) (p-C x)
  low : Lower g i (α p)

lemma Good.zero : Good g α i 0 0 :=
  ⟨(g i).zero_mem,by rw [map_zero,sub_zero]; exact Upper.zero,
    by rw [map_zero]; exact Lower.zero⟩

lemma Good.add (a : Good g α i x p) (b : Good g α i y q) : Good g α i (x+y) (p+q) := by
  refine ⟨(g i).add_mem a.hom b.hom, ?_, by rw [map_add]; exact a.low.add b.low⟩
  rw [map_add,add_sub_add_comm]
  exact a.high.add b.high

lemma Good.mul (a : Good g α i x p) (b : Good g α j y q) : Good g α (i+j) (x*y) (p*q) := by
  refine ⟨SetLike.GradedMul.mul_mem a.hom b.hom, ?_, by rw [map_mul]; exact a.low.mul b.low⟩
  have hq : Upper g j q := by
    have h := b.high
    have h' : Upper g j (q-C y) := fun n => (h n).weak (by omega)
    simpa only [sub_add_cancel] using h'.add (Upper.hom b.hom)
  have h := a.high.mul hq
  have l := (Upper.hom a.hom).mul b.high
  rw [show i-1+j = i+j-1 by omega,sub_mul] at h
  rw [show i+(j-1) = i+j-1 by omega,mul_sub] at l
  rw [map_mul]
  simpa only [sub_add_sub_cancel] using h.add l

lemma Std.lift [IsSemisimpleRing (g 0)] (s : Std g)
    (ax : α X = X) (ac : ∀ p, constantCoeff (α p) = constantCoeff p) :
    ∃ f : A →+* A[X], ∀ i x, x ∈ g i → Good g α i x (f x) := by
  have z (x : A) (hx : x ∈ g 0) : Good g α 0 x (C x) :=
    ⟨hx,by rw [sub_self]; exact Upper.zero, fun _ => s.base _⟩
  apply assemble g (Good g α)
  · apply s.homogeneous (fun i x => ∃ p, Good g α i x p)
    · exact fun i => ⟨0,Good.zero⟩
    · rintro _ _ _ ⟨p,hp⟩ ⟨q,hq⟩; exact ⟨_,hp.add hq⟩
    · rintro _ _ _ _ ⟨p,hp⟩ ⟨q,hq⟩; exact ⟨_,hp.mul hq⟩
    · exact fun x hx => ⟨_,z x hx⟩
    · intro a ha
      obtain ⟨q,hq,hl⟩ := s.center α ax ac a
      refine ⟨C a - q, ha, ?_, hl⟩
      have hh : Upper g 0 q := fun n => Cap.hom (hq n)
      rw [sub_right_comm,sub_self,sub_self]
      exact Upper.sub (Upper.zero (g := g) (i := 0)) hh
  · intro i x p q hp hq
    apply sub_eq_zero.mp
    apply separated (g := g) (i := i) ax ac
    · simpa only [sub_sub_sub_cancel_right] using hp.high.sub hq.high
    rw [map_sub]
    exact hp.low.sub hq.low
  · exact fun _ => Good.zero
  · simpa only [map_one] using z 1 SetLike.GradedOne.one_mem
  · exact fun _ _ _ _ _ a b => a.add b
  · exact fun _ _ _ _ _ _ a b => a.mul b
end ConePath
end

noncomputable section
open DirectSum
namespace ConePath
variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {g : ℤ → Submodule k A} [GradedAlgebra g]


lemma Std.below_zero (s : Std g) {x : A} (h : Cap g (-1) x) : x = 0 := by
  apply piece_ext (g := g)
  intro i
  by_cases hi : i < 0
  · exact s.base x i hi
  exact h i (by omega)

lemma Std.triangular (s : Std g) (f : A →+* A)
    (h : ∀ i x, x ∈ g i → Cap g (i-1) (f x-x)) :
    Function.Bijective f := by
  have down {j : ℤ} {x : A} (hc : Cap g j x) : Cap g (j-1) (f x-x) := by
    refine pieces g (fun z => Cap g (j-1) (f z-z)) ?_ ?_ x ?_
    · rw [map_zero,sub_zero]; exact Cap.zero
    · intro a b ha hb
      rw [map_add,add_sub_add_comm]
      exact ha.add hb
    intro i hi
    exact (h i _ (belongs g i x)).weak
      (by have hle : i ≤ j := le_of_not_gt (fun hj => hi (hc i hj)); omega)
  have finite (x : A) : ∃ n : ℕ, Cap g ((n:ℤ)-1) x := by
    refine Decomposition.inductionOn g (motive := fun x => ∃ n : ℕ, Cap g ((n:ℤ)-1) x)
      ⟨0,Cap.zero⟩ ?_ ?_ x
    · intro i a
      exact ⟨i.toNat+1,(Cap.hom a.2).weak (by omega)⟩
    · rintro a b ⟨m,hm⟩ ⟨n,hn⟩
      exact ⟨m+n,(hm.weak (by omega)).add (hn.weak (by omega))⟩
  have both (n : ℕ) (x : A) (hc : Cap g ((n:ℤ)-1) x) :
      (f x = 0 → x = 0) ∧ ∃ y, f y = x := by
    induction n generalizing x with
    | zero =>
      have z := s.below_zero (x := x) (by simpa using hc)
      exact ⟨fun _ => z,0,(map_zero _).trans z.symm⟩
    | succ n ih =>
      have hd := down hc
      rw [show ((↑(n+1):ℤ)-1)-1 = (n:ℤ)-1 by omega] at hd
      obtain ⟨hz,y,hy⟩ := ih _ hd
      constructor
      · intro hh
        have hfx := hz (by rw [map_sub,hh,map_zero,sub_zero])
        simpa only [hh,zero_sub,neg_eq_zero] using hfx
      exact ⟨x-y,by rw [map_sub,hy,sub_sub_cancel]⟩
  constructor
  · intro a b hab
    obtain ⟨n,hn⟩ := finite (a-b)
    exact sub_eq_zero.mp ((both n _ hn).1 (by rw [map_sub,hab,sub_self]))
  intro x
  obtain ⟨n,hn⟩ := finite x
  exact (both n _ hn).2

variable {B : Type*} [Ring B] [Algebra k B] {h : ℤ → Submodule k B} [GradedAlgebra h]

lemma Std.bridge [IsSemisimpleRing (g 0)] [IsSemisimpleRing (h 0)]
    (s : Std g) (t : Std h) (u : A ≃ₐ[k] B) :
    ∃ v : A ≃+* B, (∀ x ∈ g 0, v x = u x) ∧
      (∀ i x, Floor g i x → Floor h i (v x)) ∧
      (∀ i y, Floor h i y → Floor g i (v.symm y)) := by
  obtain ⟨α,ax,ac,ae⟩ := path t u.toRingEquiv
  obtain ⟨f,hf⟩ := s.lift ax ac
  let τ := atOne.comp f
  have down (i : ℤ) (x : A) (hx : x ∈ g i) : Cap g (i-1) (τ x-x) := by
    have hcap := (hf i x hx).high.evaluate
    rw [map_sub,oneC] at hcap
    exact hcap
  let v := (RingEquiv.ofBijective τ (s.triangular τ down)).trans u.toRingEquiv
  have same (x : A) (hx : x ∈ g 0) : v x = u x := by
    change u (τ x) = u x
    exact congrArg u (sub_eq_zero.mp (s.below_zero (by simpa using down 0 x hx)))
  have pos (x : A) (hx : x ∈ g 1) : part h 0 (v x) = 0 := by
    have hh := (hf 1 x hx).low.evaluate 0 zero_lt_one
    rw [ae] at hh
    exact s.zero_inj u.toRingEquiv.symm _ (belongs h 0 (v x)) hh
  have go := s.filtered t v.toRingHom pos
  have back (y : B) (hy : y ∈ h 1) : part g 0 (v.symm y) = 0 := by
    let z := part g 0 (v.symm y)
    have hz := belongs g 0 (v.symm y)
    have hh := go 1 _ (s.base (v.symm y)).rest 0 zero_lt_one
    change part h 0 (v (v.symm y-z)) = 0 at hh
    rw [map_sub,v.apply_symm_apply,map_sub,other hy (by decide),zero_sub,neg_eq_zero,
      same _ hz] at hh
    exact t.zero_inj u.toRingEquiv z hz hh
  exact ⟨v,same,go,t.filtered s v.symm.toRingHom back⟩

end ConePath
end

noncomputable section
open DirectSum
namespace ConePath
variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {g : ℤ → Submodule k A} [GradedAlgebra g]

variable {B : Type*} [Ring B] [Algebra k B] {h : ℤ → Submodule k B} [GradedAlgebra h]

lemma initial (v : A ≃+* B) (hv : ∀ i x, Floor g i x → Floor h i (v x)) :
    ∃ f : A →+* B, ∀ i x, x ∈ g i → f x = part h i (v x) := by
  let P (i : ℤ) (x : A) (y : B) := x ∈ g i ∧ y = part h i (v x)
  have hh : ∃ f : A →+* B, ∀ i x, x ∈ g i → P i x (f x) := by
    apply assemble g P
    · exact fun _ _ hx => ⟨_,hx,rfl⟩
    · exact fun _ _ _ _ hp hq => hp.2.trans hq.2.symm
    · exact fun i => ⟨(g i).zero_mem,by rw [map_zero,map_zero]⟩
    · exact ⟨SetLike.GradedOne.one_mem,by
        rw [map_one,piece (SetLike.GradedOne.one_mem : (1:B) ∈ h 0)]⟩
    · intro i x y a b ha hb
      exact ⟨(g i).add_mem ha.1 hb.1,by rw [map_add,map_add,ha.2,hb.2]⟩
    · intro i j x y a b ha hb
      exact ⟨SetLike.GradedMul.mul_mem ha.1 hb.1,by
        rw [map_mul,ha.2,hb.2,(hv i x (Floor.hom ha.1)).first (hv j y (Floor.hom hb.1))]⟩
  obtain ⟨f,hf⟩ := hh
  exact ⟨f,fun i x hx => (hf i x hx).2⟩

lemma initial_inverse (v : A ≃+* B) (hv : ∀ i x, Floor g i x → Floor h i (v x))
    (hw : ∀ i y, Floor h i y → Floor g i (v.symm y))
    (f : A →+* B) (l : B →+* A)
    (hf : ∀ i x, x ∈ g i → f x = part h i (v x))
    (hl : ∀ i y, y ∈ h i → l y = part g i (v.symm y)) :
    Function.LeftInverse l f := by
  intro x
  refine Decomposition.inductionOn g (motive := fun a => l (f a) = a) ?_ ?_ ?_ x
  · rw [map_zero,map_zero]
  · intro i a
    rw [hf i a a.2,hl i _ (belongs _ _ _)]
    have hh := hw (i+1) _ (hv i a (Floor.hom a.2)).rest i (by omega)
    rw [map_sub,v.symm_apply_apply,map_sub,piece a.2,sub_eq_zero] at hh
    exact hh.symm
  · intro a b ha hb; rw [map_add,map_add,ha,hb]

lemma graded [IsSemisimpleRing (g 0)] [IsSemisimpleRing (h 0)]
    (s : Std g) (t : Std h) (u : A ≃ₐ[k] B) :
    ∃ φ : A ≃ₐ[k] B, ∀ i, Set.image (fun a => φ a) (g i : Set A) = (h i : Set B) := by
  obtain ⟨v,ha,hv,hw⟩ := s.bridge t u
  obtain ⟨f,hf⟩ := initial v hv
  obtain ⟨l,hl⟩ := initial v.symm hw
  have hlf := initial_inverse v hv hw f l hf hl
  have hfl := initial_inverse v.symm hw hv l f hl hf
  let w := RingEquiv.ofBijective f ⟨hlf.injective,hfl.surjective⟩
  let φ : A ≃ₐ[k] B := {
    w with
    commutes' := by
      intro r
      change f (algebraMap k A r) = _
      rw [hf 0 _ (scalar0 g r),ha _ (scalar0 g r),u.commutes,piece (scalar0 h r)] }
  refine ⟨φ,?_⟩
  intro i
  ext y
  constructor
  · rintro ⟨a,ha,rfl⟩
    change f a ∈ h i
    rw [hf i a ha]
    exact belongs _ _ _
  intro hy
  refine ⟨l y,?_,hfl y⟩
  change l y ∈ g i
  rw [hl i y hy]
  exact belongs _ _ _
end ConePath

end
