import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74679 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33541743 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩
    ]
    output := 19
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
