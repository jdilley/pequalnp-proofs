import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2951_aux

def exactRel (a b c D : Nat)
    (X : Fin a → Fin b → (Fin D → Fin 3))
    (Y : Fin b → Fin c → (Fin D → Fin 3))
    (Z : Fin c → Fin a → (Fin D → Fin 3)) : Prop :=
  ∀ i j j' h h' i',
    (X i j + Y j' h + Z h' i' = 0) ↔ (i = i' ∧ j = j' ∧ h = h')

lemma potentials_iff (a b c D : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (X : Fin a → Fin b → (Fin D → Fin 3))
    (Y : Fin b → Fin c → (Fin D → Fin 3))
    (Z : Fin c → Fin a → (Fin D → Fin 3)) :
    exactRel a b c D X Y Z ↔
      ∃ (P : Fin a → (Fin D → Fin 3)) (Q : Fin b → (Fin D → Fin 3))
          (R : Fin c → (Fin D → Fin 3)),
        (∀ i j, X i j = P i - Q j) ∧ (∀ j h, Y j h = Q j - R h) ∧
        (∀ h i, Z h i = R h - P i) ∧
        Function.Injective (fun t : Fin a × Fin b × Fin c => P t.1 + Q t.2.1 + R t.2.2) := by
  constructor
  · intro hEx
    let i0 : Fin a := ⟨0, ha⟩
    let j0 : Fin b := ⟨0, hb⟩
    let h0 : Fin c := ⟨0, hc⟩
    let P : Fin a → (Fin D → Fin 3) := fun i => - Z h0 i
    let Q : Fin b → (Fin D → Fin 3) := fun j => Y j h0
    let R : Fin c → (Fin D → Fin 3) := fun h => Y j0 h0 - Y j0 h
    have hX : ∀ i j, X i j = P i - Q j := by
      intro i j
      have h00 := (hEx i j j h0 h0 i).2 ⟨rfl, rfl, rfl⟩
      rw [← sub_eq_zero]
      calc X i j - (P i - Q j) = X i j + Y j h0 + Z h0 i := by dsimp [P, Q]; abel
        _ = 0 := h00
    have hZ : ∀ h i, Z h i = R h - P i := by
      intro h i
      have h00 := (hEx i j0 j0 h h i).2 ⟨rfl, rfl, rfl⟩
      rw [hX i j0] at h00
      rw [← sub_eq_zero]
      calc Z h i - (R h - P i) = (P i - Q j0) + Y j0 h + Z h i := by dsimp [P, Q, R]; abel
        _ = 0 := h00
    have hY : ∀ j h, Y j h = Q j - R h := by
      intro j h
      have h00 := (hEx i0 j j h h i0).2 ⟨rfl, rfl, rfl⟩
      rw [hX i0 j, hZ h i0] at h00
      rw [← sub_eq_zero]
      calc Y j h - (Q j - R h) = (P i0 - Q j) + Y j h + (R h - P i0) := by abel
        _ = 0 := h00
    refine ⟨P, Q, R, hX, hY, hZ, ?_⟩
    rintro ⟨i, j, h⟩ ⟨i', j', h'⟩ heq
    have hsum : X i j' + Y j h' + Z h i' = 0 := by
      rw [hX i j', hY j h', hZ h i']
      calc (P i - Q j') + (Q j - R h') + (R h - P i')
          = (P i + Q j + R h) - (P i' + Q j' + R h') := by abel
        _ = 0 := sub_eq_zero.mpr heq
    obtain ⟨rfl, hj, hh⟩ := (hEx i j' j h' h i').1 hsum
    subst hj hh
    rfl
  · rintro ⟨P, Q, R, hX, hY, hZ, hInj⟩ i j j' h h' i'
    have hs : X i j + Y j' h + Z h' i' = (P i + Q j' + R h') - (P i' + Q j + R h) := by
      rw [hX i j, hY j' h, hZ h' i']
      abel
    rw [hs, sub_eq_zero]
    rw [hInj.eq_iff (a := (i, j', h')) (b := (i', j, h))]
    simp only [Prod.mk.injEq]
    tauto

lemma card_bound (a b c D : Nat)
    (X : Fin a → Fin b → (Fin D → Fin 3))
    (Y : Fin b → Fin c → (Fin D → Fin 3))
    (Z : Fin c → Fin a → (Fin D → Fin 3))
    (hEx : exactRel a b c D X Y Z) : a * b * c ≤ 3 ^ D := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases hc : c = 0
  · simp [hc]
  obtain ⟨P, Q, R, -, -, -, hInj⟩ :=
    (potentials_iff a b c D (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hc) X Y Z).1 hEx
  have hle := Fintype.card_le_of_injective _ hInj
  simpa [Fintype.card_prod, mul_assoc] using hle

lemma cube_iff (k D : Nat) :
    (∃ X Y Z, exactRel (3 ^ k) (3 ^ k) (3 ^ k) D X Y Z) ↔ 3 * k ≤ D := by
  constructor
  · rintro ⟨X, Y, Z, hEx⟩
    have hle := card_bound (3 ^ k) (3 ^ k) (3 ^ k) D X Y Z hEx
    have hpow : 3 ^ (3 * k) ≤ 3 ^ D := by
      calc 3 ^ (3 * k) = 3 ^ (k + k + k) := by rw [show 3 * k = k + k + k by omega]
        _ = 3 ^ k * 3 ^ k * 3 ^ k := by simp only [pow_add]
        _ ≤ 3 ^ D := hle
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 3)).1 hpow
  · intro hk
    let e : Fin (3 ^ k) ≃ (Fin k → Fin 3) :=
      Fintype.equivOfCardEq (by simp)
    let P : Fin (3 ^ k) → (Fin D → Fin 3) := fun i d =>
      if h : d.val < k then e i ⟨d.val, h⟩ else 0
    let Q : Fin (3 ^ k) → (Fin D → Fin 3) := fun j d =>
      if h : k ≤ d.val ∧ d.val < 2 * k then e j ⟨d.val - k, by omega⟩ else 0
    let R : Fin (3 ^ k) → (Fin D → Fin 3) := fun r d =>
      if h : 2 * k ≤ d.val ∧ d.val < 3 * k then e r ⟨d.val - 2 * k, by omega⟩ else 0
    let X : Fin (3 ^ k) → Fin (3 ^ k) → (Fin D → Fin 3) := fun i j => P i - Q j
    let Y : Fin (3 ^ k) → Fin (3 ^ k) → (Fin D → Fin 3) := fun j h => Q j - R h
    let Z : Fin (3 ^ k) → Fin (3 ^ k) → (Fin D → Fin 3) := fun h i => R h - P i
    refine ⟨X, Y, Z, (potentials_iff (3 ^ k) (3 ^ k) (3 ^ k) D (by positivity) (by positivity) (by positivity) X Y Z).2 ?_⟩
    refine ⟨P, Q, R, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    rintro ⟨i, j, r⟩ ⟨i', j', r'⟩ heq
    dsimp only at heq
    have hi : i = i' := by
      apply e.injective
      funext s
      have hval := congrFun heq ⟨s.val, by omega⟩
      have h1 : (P i + Q j + R r) ⟨s.val, by omega⟩ = e i s := by
        simp [P, Q, R, s.isLt, show ¬ (k ≤ s.val) by omega, show ¬ (2 * k ≤ s.val) by omega]
      have h2 : (P i' + Q j' + R r') ⟨s.val, by omega⟩ = e i' s := by
        simp [P, Q, R, s.isLt, show ¬ (k ≤ s.val) by omega, show ¬ (2 * k ≤ s.val) by omega]
      rw [h1, h2] at hval
      exact hval
    have hj : j = j' := by
      apply e.injective
      funext s
      have hval := congrFun heq ⟨k + s.val, by omega⟩
      have h1 : (P i + Q j + R r) ⟨k + s.val, by omega⟩ = e j s := by
        simp [P, Q, R, show ¬ (k + s.val < k) by omega, show k ≤ k + s.val ∧ k + s.val < 2 * k by omega,
          show ¬ (2 * k ≤ k + s.val) by omega]
      have h2 : (P i' + Q j' + R r') ⟨k + s.val, by omega⟩ = e j' s := by
        simp [P, Q, R, show ¬ (k + s.val < k) by omega, show k ≤ k + s.val ∧ k + s.val < 2 * k by omega,
          show ¬ (2 * k ≤ k + s.val) by omega]
      rw [h1, h2] at hval
      exact hval
    have hr : r = r' := by
      apply e.injective
      funext s
      have hval := congrFun heq ⟨2 * k + s.val, by omega⟩
      have h1 : (P i + Q j + R r) ⟨2 * k + s.val, by omega⟩ = e r s := by
        simp [P, Q, R, show ¬ (2 * k + s.val < k) by omega, show ¬ (2 * k + s.val < 2 * k) by omega,
          show 2 * k ≤ 2 * k + s.val ∧ 2 * k + s.val < 3 * k by omega]
      have h2 : (P i' + Q j' + R r') ⟨2 * k + s.val, by omega⟩ = e r' s := by
        simp [P, Q, R, show ¬ (2 * k + s.val < k) by omega, show ¬ (2 * k + s.val < 2 * k) by omega,
          show 2 * k ≤ 2 * k + s.val ∧ 2 * k + s.val < 3 * k by omega]
      rw [h1, h2] at hval
      exact hval
    subst hi hj hr
    rfl

end PEqualNP.Outside.L_lib_2951_aux

open PEqualNP.Outside.L_lib_2951_aux in
theorem PEqualNP.Outside.L_lib_2951 : (let exact := fun (a b c D : Nat)
    (X : Fin a → Fin b → (Fin D → Fin 3))
    (Y : Fin b → Fin c → (Fin D → Fin 3))
    (Z : Fin c → Fin a → (Fin D → Fin 3)) =>
  ∀ i j j' h h' i',
    (X i j + Y j' h + Z h' i' = 0) ↔ (i = i' ∧ j = j' ∧ h = h')
(∀ a b c D, 0 < a → 0 < b → 0 < c → ∀ X Y Z,
  exact a b c D X Y Z ↔
    ∃ (P : Fin a → (Fin D → Fin 3)) (Q : Fin b → (Fin D → Fin 3))
        (R : Fin c → (Fin D → Fin 3)),
      (∀ i j, X i j = P i - Q j) ∧ (∀ j h, Y j h = Q j - R h) ∧
      (∀ h i, Z h i = R h - P i) ∧
      Function.Injective (fun t : Fin a × Fin b × Fin c => P t.1 + Q t.2.1 + R t.2.2)) ∧
(∀ a b c D X Y Z, exact a b c D X Y Z → a*b*c ≤ 3^D) ∧
∀ k D : Nat, (∃ X Y Z, exact (3^k) (3^k) (3^k) D X Y Z) ↔ 3*k ≤ D) := by
  exact ⟨fun a b c D ha hb hc X Y Z => potentials_iff a b c D ha hb hc X Y Z,
    fun a b c D X Y Z h => card_bound a b c D X Y Z h,
    fun k D => cube_iff k D⟩
