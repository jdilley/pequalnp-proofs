import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74091 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983521 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩
    ]
    output := 21
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
