import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74249 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080935 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 19]⟩
    ]
    output := 20
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
