import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74495 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33078759 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 19]⟩
    ]
    output := 20
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
