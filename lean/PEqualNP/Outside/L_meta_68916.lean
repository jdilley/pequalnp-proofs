import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68916 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6525897758 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 24]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 26]⟩
    ]
    output := 27
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
