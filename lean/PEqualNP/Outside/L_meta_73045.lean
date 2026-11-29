import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73045 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658345 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 20]⟩
    ]
    output := 21
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
