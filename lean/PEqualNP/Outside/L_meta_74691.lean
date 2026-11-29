import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74691 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33553895 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 17]⟩
    ]
    output := 18
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
