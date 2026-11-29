import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72505 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494631 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩
    ]
    output := 24
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
