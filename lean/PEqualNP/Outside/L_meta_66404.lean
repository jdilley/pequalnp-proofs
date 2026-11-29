import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66404 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41921638480 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 27]⟩
    ]
    output := 28
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
