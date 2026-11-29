import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72547 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495553 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 22]⟩
    ]
    output := 23
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
