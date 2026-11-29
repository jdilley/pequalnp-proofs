import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64294 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161894 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩
    ]
    output := 22
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
