import Target
import ConePath

theorem wishpool_solution : wishpool_target_prop := by
  intro k A B _ _ _ _ _ g h _ _ hg hh sg sh ag ah hu
  obtain ⟨u⟩ := hu
  exact ConePath.graded (g := g) (h := h) ⟨hg,ag⟩ ⟨hh,ah⟩ u
