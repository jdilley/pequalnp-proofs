import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76120 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57037719901 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [24, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 26]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 28]⟩
    ]
    output := 29
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
