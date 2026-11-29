import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68768 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32310999652 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 26]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 28]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 30]⟩
    ]
    output := 31
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
