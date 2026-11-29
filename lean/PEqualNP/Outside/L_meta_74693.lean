import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74693 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33553903 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩
    ]
    output := 15
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
