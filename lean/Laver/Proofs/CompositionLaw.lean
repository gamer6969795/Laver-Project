import Laver.Row13

theorem Laver.Solved.CompositionLaw : Laver.Targets.CompositionLaw := by
  intro m a b c ha ha' hb hb' hc hc'
  obtain ⟨_, _, e, h⟩ := Laver.Row13.comp_op ha ha' hb hb'
  have : Laver.op (2 ^ m) a (b + 1) - 1 = Laver.Row13.cmp m a b := by omega
  rw [this]; exact h c hc hc'
