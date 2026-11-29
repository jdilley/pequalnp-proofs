import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77976__k10_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega
def dom_17 : Nat := 0xa000a000a000a
def goal_17 : Nat := 0xa000800080000
def roots_17 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_147 : Nat := 0xf0f00000
def goal_147 : Nat := 0xe0800000
def roots_147 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]
def dom_157 : Nat := 0xff0000000000
def goal_157 : Nat := 0xe80000000000
def roots_157 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
def dom_165 : Nat := 0xa0a0a0a0a0a0a0a
def goal_165 : Nat := 0xa0a08080a080000
def roots_165 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_173 : Nat := 0xaa00aa00aa00aa
def goal_173 : Nat := 0xaa00a800880000
def roots_173 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_180 : Nat := 0xf000f000f000f
def goal_180 : Nat := 0xa000800080000
def roots_180 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_195 : Nat := 0xf0f00000f0f00000
def goal_195 : Nat := 0xe0a00000e0800000
def roots_195 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_197 : Nat := 0xff000000ff00
def goal_197 : Nat := 0xe8000000e000
def roots_197 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
def dom_209 : Nat := 0xf0f0f0f0
def goal_209 : Nat := 0xe080e000
def roots_209 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_215 : Nat := 0xff00ff0000000000
def goal_215 : Nat := 0xea00e80000000000
def roots_215 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
def dom_217 : Nat := 0xffff0000
def goal_217 : Nat := 0xea880000
def roots_217 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_221 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_221 : Nat := 0xaaaaa8a8aa88a000
def roots_221 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_224 : Nat := 0xf0f0f0f0f0f0f0f
def goal_224 : Nat := 0xa0a08080a080000
def roots_224 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_225 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_225 : Nat := 0xe0a0e0a0e080e000
def roots_225 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_226 : Nat := 0xff00ff00ff00ff
def goal_226 : Nat := 0xaa00a800880000
def roots_226 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_227 : Nat := 0xff00ff00ff00ff00
def goal_227 : Nat := 0xea00e800ea00e000
def roots_227 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_228 : Nat := 0xffff0000ffff
def goal_228 : Nat := 0xe8a80000e000
def roots_228 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_229 : Nat := 0xffff0000ffff0000
def goal_229 : Nat := 0xeaaa0000ea880000
def roots_229 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_230 : Nat := 0xffffffff
def goal_230 : Nat := 0xea88e000
def roots_230 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_231 : Nat := 0xffffffff00000000
def goal_231 : Nat := 0xeaaae8a800000000
def roots_231 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_232 : Nat := 0xffffffffffffffff
def goal_232 : Nat := 0xeaaae8a8ea88e000
def roots_232 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_17
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (17, 19), (17, 49), (33, 35), (33, 49)]
def r1sG : List Nat := [3, 3, 17, 17, 33, 33]
def r2sG : List Nat := [19, 35, 19, 49, 35, 49]
def mpG : Nat := 0x3f
def pool6G : List Nat := [18705139442451, 36297057047331, 3440555274531, 36356949746481, 18833483178801, 18704634155795, 3371601957651, 18765000545043, 18705139438355, 3372106191635, 3311471371027, 3371600913171, 18705137476371, 18705138524947, 36297325486867, 3440825672467, 3372104233235, 3311975739667, 36297324572947, 18765268070675]
def xsM : List Nat := roots_17.map (· &&& dom_17)
def goalM : Nat := goal_17 &&& dom_17
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8f7fd5fb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a00000000000a0000000a00000008000800080008
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000c0000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000002d0000000000000017
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 3 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_17 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_17 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)], [(0xcccccccc, 30)], [(0xffff0000, 16)], [(0xcccc0000cccc, 14), (0xcccccccc, 30)], [(0xcccc0000cccc, 14), (0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_17 == dom_17) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_17 goalM u ys) : RunD dom_17 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_17 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := z_3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_17 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_17 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_17 roots_17 goal_17 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_17 goal_17 := by
    have h0 : isConstB dom_17 goal_17 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_17
theorem low_17 : Lower dom_17 roots_17 goal_17 4 := S_17.noCircuit
namespace S_147
def pairsG : List (Nat × Nat) := [(21, 23), (21, 29), (22, 23), (22, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [21, 21, 22, 22, 28, 28]
def r2sG : List Nat := [23, 29, 23, 30, 29, 30]
def mpG : Nat := 0x3f
def pool6G : List Nat := [24279921859863, 30876890961693, 23210373881373, 30881168694558, 24309868731678, 24279803959063, 23184587691799, 24284116162327, 24279921858327, 23184705197847, 23180292332823, 23184587300119, 24279921401111, 24279921794327, 30876991626519, 23210475003159, 23184704740887, 23180410166807, 30876991561239, 24284216761879]
def xsM : List Nat := roots_147.map (· &&& dom_147)
def goalM : Nat := goal_147 &&& dom_147
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2b3d9b74
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000c0c0000000000000a0a00000
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000c0000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000002d0000000000000017
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 3 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_147 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_147 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)], [(0xaa00aa00aa00aa, 7)], [(0xcc00cc00cc00cc, 6)], [(0x2222222222222222, 1), (0xaa00aa00aa00aa, 7)], [(0x2222222222222222, 1), (0xcc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_147 == dom_147) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_147 goalM u ys) : RunD dom_147 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_147 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := z_3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_147 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_147 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_147 roots_147 goal_147 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_147 goal_147 := by
    have h0 : isConstB dom_147 goal_147 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_147
theorem low_147 : Lower dom_147 roots_147 goal_147 4 := S_147.noCircuit
namespace S_157
def pairsG : List (Nat × Nat) := [(41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [43, 45, 43, 46, 45, 46]
def mpG : Nat := 0x3f
def pool6G : List Nat := [46356323249451, 48555312950061, 45269662772781, 48559590944046, 46369157623086, 46356272720683, 45261056191275, 46360584661803, 46356323248939, 45261106588459, 45256761093419, 45261056060715, 46356323052843, 46356323183915, 48555346505003, 45269696523563, 45261106392619, 45256811556395, 48555346439723, 46360618151467]
def xsM : List Nat := roots_157.map (· &&& dom_157)
def goalM : Nat := goal_157 &&& dom_157
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x47cc91f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000cc00000000000000aa0000000000
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000c0000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000002d0000000000000017
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 3 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_157 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_157 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)], [(0xa0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c, 2)], [(0x2222222222222222, 1), (0xa0a0a0a0a0a0a0a, 3)], [(0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_157 == dom_157) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_157 goalM u ys) : RunD dom_157 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_157 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := z_3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_157 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_157 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_157 roots_157 goal_157 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_157 goal_157 := by
    have h0 : isConstB dom_157 goal_157 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_157
theorem low_157 : Lower dom_157 roots_157 goal_157 4 := S_157.noCircuit
theorem low_165 : Lower dom_165 roots_165 goal_165 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a00, 17, 25)] (by decide +kernel) (by decide +kernel) low_17
theorem low_173 : Lower dom_173 roots_173 goal_173 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a0, 33, 37)] (by decide +kernel) (by decide +kernel) low_17
theorem low_180 : Lower dom_180 roots_180 goal_180 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a, 18, 19)] (by decide +kernel) (by decide +kernel) low_17
theorem low_195 : Lower dom_195 roots_195 goal_195 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000000000000, 21, 53)] (by decide +kernel) (by decide +kernel) low_147
theorem low_197 : Lower dom_197 roots_197 goal_197 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000000000, 11, 43)] (by decide +kernel) (by decide +kernel) low_157
theorem low_209 : Lower dom_209 roots_209 goal_209 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000, 7, 23)] (by decide +kernel) (by decide +kernel) low_147
theorem low_215 : Lower dom_215 roots_215 goal_215 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000000000, 41, 57)] (by decide +kernel) (by decide +kernel) low_157
theorem low_217 : Lower dom_217 roots_217 goal_217 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000, 26, 30)] (by decide +kernel) (by decide +kernel) low_147
theorem low_221 : Lower dom_221 roots_221 goal_221 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0, 9, 13)] (by decide +kernel) (by decide +kernel) low_165
theorem low_224 : Lower dom_224 roots_224 goal_224 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 18, 19)] (by decide +kernel) (by decide +kernel) low_165
theorem low_225 : Lower dom_225 roots_225 goal_225 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000, 7, 23)] (by decide +kernel) (by decide +kernel) low_195
theorem low_226 : Lower dom_226 roots_226 goal_226 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 18, 19)] (by decide +kernel) (by decide +kernel) low_173
theorem low_227 : Lower dom_227 roots_227 goal_227 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000, 9, 25)] (by decide +kernel) (by decide +kernel) low_197
theorem low_228 : Lower dom_228 roots_228 goal_228 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff00, 5, 13)] (by decide +kernel) (by decide +kernel) low_197
theorem low_229 : Lower dom_229 roots_229 goal_229 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000, 26, 30)] (by decide +kernel) (by decide +kernel) low_195
theorem low_230 : Lower dom_230 roots_230 goal_230 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0, 9, 13)] (by decide +kernel) (by decide +kernel) low_209
theorem low_231 : Lower dom_231 roots_231 goal_231 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff0000000000, 38, 46)] (by decide +kernel) (by decide +kernel) low_215
namespace S_232
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (5, 13), (5, 37), (6, 14), (7, 15), (7, 23), (7, 39), (9, 13), (9, 25), (10, 14), (11, 15), (11, 27), (11, 43), (12, 13), (12, 14), (17, 19), (17, 25), (17, 49), (18, 19), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 37), (33, 49), (34, 35), (36, 37), (38, 39), (38, 46), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (48, 49), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 7, 7, 7, 9, 9, 10, 11, 11, 11, 12, 12, 17, 17, 17, 18, 21, 21, 21, 22, 22, 24, 26, 26, 28, 28, 33, 33, 33, 34, 36, 38, 38, 41, 41, 41, 42, 42, 44, 44, 48, 50, 52, 54, 54, 56, 58, 58, 60, 60]
def r2sG : List Nat := [19, 35, 13, 37, 14, 15, 23, 39, 13, 25, 14, 15, 27, 43, 13, 14, 19, 25, 49, 19, 23, 29, 53, 23, 30, 25, 27, 30, 29, 30, 35, 37, 49, 35, 37, 39, 46, 43, 45, 57, 43, 46, 45, 46, 49, 51, 53, 55, 62, 57, 59, 62, 61, 62]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [39840487707405, 30877527452942, 12284549214990, 19830033550867, 37397188190995, 37478894746899, 65984490060057, 39738011749669, 57355969704229, 41812447804711, 48409047076142, 18769916661261, 28609065594125, 10119229941006, 24370083674894, 24366222741007, 65993081693459, 57222137721619, 18834172359955, 18782734192151, 45261376075051, 9926645714446, 55018968914201, 64021757368611, 42014378375473, 26410662444557, 41958511427109, 63845160586515, 23210979573267, 24280189177367, 23347812243225, 37547578109475]
def xsM : List Nat := roots_232.map (· &&& dom_232)
def goalM : Nat := goal_232 &&& dom_232
def NN : Nat → Nat
  | 4 => 3
  | 5 => 19
  | 6 => 392
  | 7 => 397
  | 8 => 45
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb8975395a04f30a230b85c02
  | 5, 0 => 0xeb46b202e0e24857dd1a5b1cdc3ffd25d32568d5ce1d15f8c67cb4afc5f6d1f3a62852fda193dd33945f2c9084c40de36e9a1e1b6c511bf351efc02747c8350f3d5962f30be6793408fb1baf
  | 6, 0 => 0x2c4735cb2bc1b1ad2a410c0328f2496d28ebeb2e28d62a6228d0b9a82866bf5627999bb0251c3a1e24fa72c024df4c9e233e83e621f40ce01feea6f71f2d38701ed2190f1eaca2dd1df565bf1d626beb1d5a1b4b1d0150791ce8b2cb1c47a89d19524f0518917f9418437671183e413117e5a7ad172911e4170d28fa165bdebe13ab2e5f1187f1221182c6e91117f30010d6ef0210ac4a07108dfb000f713d840f0a2ca10ef87a470e73d9ef0e377fd10e29ee160dcca99c0ca6130f0c76b2fc0b760dc10a1c88f4097f42550853dc1107fe25ca07f0940f07e5086e071ebcc605ff1874052b232704f490800446c58201997a05018f91e40104b42a006610b3
  | 6, 1 => 0x5558711b55285395547c7bae542a3bbc53be0054530b24bc52b8179651eea6ae50b00b3f4f5a6fd74f23a3794e4076434dae62e54d24cf014cd1cab54ca149aa4b3060ba4926b51048ea497247841ced4762397845dc9cc343efcc0b43cfd022439c6158438b75574323f83b41a43438418147613e7a10813e2909bb3d521b503d12fa423ccde6b33bcc4b8e3bc2caa43b97b0ca3b7fb3a03ac40a993a87e35f39a6d15b3961e227394fcac6389e3ae43837a200378bca1936cf345036936f6835c3171d3582312934d6594234cf50ab340c055d329818b032887c6f314fc4ae30b6d8d530b4684030341d6c2ff3f7d72d7eac952d1399f12cdb62292c9221e7
  | 6, 2 => 0x80e86ade809566178073565a7fb1a2377f68fc7a7e6b005c7bb243c27ac9b1e879991c2c797ec6d17976ef1677b942fa76ec036775195700747c25d673e5892d72c6c33e706fc19e703978876f658ee36f0092436df384186dbf36646d19a2926cee2f236cb4bf456b2864856a9c120568f3bf6068e3f7b4689eda7668377a7466e4cb6d66759eef6606f8156564da556539ae4664ef0a7e6412729762564a4f61a8bd0c616d20b061609c4c60b6159e605ea91860273d5c6002e81d5fb4db715f3454965ef83f6a5c8e153c5c4850ef5c019c665b141d7459cc583a588ad642581d1f7957c41e7d578b36a35745e0fb571071d556572be5557f5c91557784d6
  | 6, 3 => 0xa7b2ffc7a76b4f4da6f93ceba6bf7766a6768364a5ecf5e0a50c7df5a4e102aba4bc745ba3622b25a34fd1cea2aec48fa02b74939fc62d649fa581e59f67cab99e9987a39e7211cb9d6407ef9bb404629b5baa0a9af25679991be7ad98dbb86e98b790f996793360952250039490138394603ffe934f2dc4933732b1933689f892bf5822927e36f29263d17091d7069f918848ba910e8f9a9020e8b38e26e5f78ce6acb38c0b847c8b4eeeb38b34a47b8a7a9db88a0ac79e8a0a542789cec5d1896860d3888a45368882c86f880cdd5b87f0511687d4a50f87bae71d8782d64e84fccbd184952cea843a120c83e6370c8392ebcb82771924819b4b0880f5fc99
  | 6, 4 => 0xd4ae00d2d45a651bd2b65212d1370284d03db7cad000b71fcfa9f353cf6ae6fbcdd98301cd286b2bcc760ad8cc42fc48c9fd1b09c99bdb61c93653c2c8c76db2c8a2587dc89b3aa8c85246a6c7e9128dc74e34aac610ee06c5c9a184c531a405c406c3f6c2ef53cbc2d474bfc1e22041c14fc581c1438dfbbfb4dfb5bf5bba09bf169989beb94159bcf98975bc6cc413bbbb2494bb31e145baae59b9ba91991db9e5b3fab978f1bfb79bd4deb749d50ab73c469db6dc7f86b649f21fb5f33b80b5e54624b4cc6c9eb4c8726fb33c1a95affef67faeb1faadae7a07f8ae110ad7adce3011adcd0863ad2c0b55abb1a6e8aaf860f8aab60831aa32de0ca8fc3611
  | 6, 5 => 0xfba0428cfb2f6e18fad3ffe0fac5e212fabf7c7efa9321d7fa8559f5f9f5fb7ff7ce0057f6b5bc52f5c605cbf59c783ef46a8f0ff4528fd5f3431f07f27b317ef276b0dbf245a6a0f21939acf0ffaaaeefa703a7ef7674cfef19bf5fee82c328ee2e8df6ed12e262ece0124eecdc5d87ecaefd5dec9aa4e8ec41d777ec15bfe8ebe2db01ebc3728bea33ef28e9a06d57e8634e53e74d65a6e542f83be5059c48e4370962e307bc93e2ea9506e2d0e57ee27a972be1c1513be0e4ad7be0b0c46fe0462ef4dfbc489adf5e7ba2df4497afdd437460dc240b61db657adada6c3fcbda610e3bd9a14ef6d8bdf00cd83420ded74d948cd666a11bd5cf0959d4eb284e
  | 6, 6 => 0xff49e5b7fe6faf54fe30a46dfdf4a2a0fdb13b06fd90ee05fd83067ffd6000ee
  | 7, 0 => 0x23fc0e4422f2b390226d9e5f220a9a9b21f40ce021d460ea2039fdd7201138cd1feab86f1f601c511eb180c41d42c60e1bd38e271b9b06e31ae554351a44266019edd2a919b15e6819728323194d07b418bc18ae18b98c20184d71d418035660178028051658ec5614c25be7147be17a1444561113ec0a3313b478a212fd05a5128177ed126f593f11f546a611c9fc5910eee49c10dfc44d10bcd6ce108cbea20f970d4b0ed48efb0eccb7400e62c7b30de1f81f0d359d660d31a8270cda57470cd4669f0b8daa5b0aeb161509d69a7109c8d28f0801277907e6419707852a5a07540f080670b57b0626d8910499b2c102f5fddb01c0cf2f00f26ece002f4827
  | 7, 1 => 0x4c50a0f34b0d46544a0c99e049e5240849c137dd48bfad1f48be36e94749554c470ecdb246e757da452bb7f6448b584243cfd0224323f83b4298d5fc42676272417604ab3ff1a89f3fe16c1f3fd242ec3eca17bc3e51fe3b3e22f7d83e0800243da3a9703da141243d7b1e3a3cc117773c5cd0913c153f903bcc4b8e3b8c25f93b41294f3aa5adab3a36cad5395780d438f32a20386dc6753860df7e380b1a5e37fc88ca376a4f6936aa157736209e1534bd92e334bca48e33ac4949335a9b0e333c7658332ee49d32ba0bc332b9d01931c32ec331701ec530b17a1b3092a0e22f57be142ee5f83b2ea7d59d2d6782ad292c0d9728f2496d2880e0ed24f1d90e
  | 7, 2 => 0x7dd7bdf57c3a52057c1b05047bdc910e7a98c0657a51c30478e4f5a278101b4376abcfae768e6365764d3db575a33707748bed8274289a0071e3fb2170e422b0700149d46f321f156ee55b736e13b8366d5d4dc16bf5ec266bbf6b7e6af4746f6a0e5a8069904ec968f8c50e68906bde6874221a686021f6679e3ab867360e8c6722ad0067108e52664a2e4d655e0be164bb1a686438425e63ff7f4762a89ff760c081b76014a9d06013f4555df820a75d3edab75cfc81f05bf8a09c58bcfd2358652e3d571071d556cff38d5619d07f55bf66c7555e780a533d435d52c6dafb5169512f50ba5f8b5015e3964fddd8694f85907a4f4e6d214cae6cf64c8d80f4
  | 7, 3 => 0xa64e8b36a3ac4ce7a039bc459f9b20929f36c9de9e2954c09deb9d439d3b975e9ce2885c9ca6bdbc9c26fc249bea8a5f9b237b579b0e758499f9d8c398fd6fd79839f57d9790a9e097181da9960bbbd995cb9afe95a701659549597394ea21509492ddb29353153f92a935379291ef969244de839242763790dec3a2902d5b0c8faa1b9f8f9730f68f0252678e6a85208dbf9f568d4f66ca8cac4f718c6c5e0d8c0b847c8b9a7c8c8b3625d88ac1d3288a7a9a9d895dd9a18911bc2488c8f86088ad1ada88a3b6dc889ee77a87a84624868acfaf85b3ccb1852f6aa284fccbd184135e95836a9b7e83490ab08284318981f06d1280b185227f2d59fd7f1e4fa9
  | 7, 4 => 0xcdef810bcd9702facd52d7cdcb78c448cb41d630cad7f953ca2c216cc9ad816cc972257ac92fe007c90dcec6c8a2587dc7abb727c753aa54c6579413c629c73fc5af49adc58557c3c5547d17c2d474bfc0edcc81c060a091c02126d4bfa320febf75efa6bebd2cbbbdbc8780bd541193bd15572dbab4727aba53eca2ba2b822db9c192a0b9653685b940c30cb7acf0edb749d50ab68d3f41b535655eb49043bcb4552c9db35ff266b34b2de9b0b62913b084e60eb03b1c5faff87daeaf359018ae6ff2a8adb8d1c0ad1f9a1cacd99b96abb1a6e8ab8e1314ab7128a0aabb0592aa70fe3daa6baa8ba9536d8da92e1f67a906a98fa8fc3611a7de7870a70cc526
  | 7, 5 => 0xf6b22f67f61649e1f56a71faf4c886ecf452118af3c7c120f2feec90f26d989ff24622c7f1dccc71f198da04f179c596ef2e9b0feee28738eecba126ee9b0dd6ee82c328ee18b783ee12c54ded95a377ed5a8c58ece124ddecc677f9ebed4b1aeb406b8fea7e1bbfe9d243d8e9a9cac8e8dba282e8a202a5e72b167be6527f1ce5f93c5de4386609e3cc9162e3963e6de27a972be1f09bdde0b0bd65df0b1436ddb2f137dd44ebefdd09d483db3264eddb2c04c2dae1e332dab6ff36da5a94e6d992242bd80e38fad4b4a79ed45050ead43a869fd428db12d358ca24d24ac501d15e3226d11892ced111535ad0c9d227d0bc3a17d0657b73ce8e225cce16f6e3
  | 7, 6 => 0xffb3f673ff123350fdf4a2a0fda9c5a0fd76da79fd1304b1fbadfa39fb6d2ecff9a8b337f7fa7a3ef7af6be0f78cfa2ef75ba0ad
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1f56a71faee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75df820a75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f05050f0f05050f0f00ff00ff00ff00ff0055005500ff00ff0000ffff0000ffff0000aaaa0000aaaa00000000ffffffff00000000aaaaaaaa
  | 0, 1 => 0x33330000333300003322332233223322330033003300330032323232323232323030303030303030222222222222222211113333111133331111111133333333
  | 0, 2 => 0x66666666666666665555ffff5555ffff55555555ffffffff55555555555555553737373737373737337733773377337733333333333333333333333300000000
  | 0, 3 => 0x88888888888800008888888888008800888888888080808088888888000000008888880088888800888800008888000080808080808080807777777777777777
  | 0, 4 => 0xaaaa888888888888aaaa0000aaaa0000aa88aa88aa88aa88aa00aa00aa00aa00a8a8a8a8a8a8a8a8a8a8a8a888888888a0a0a0a0a0a0a0a08888888888888888
  | 0, 5 => 0xaaaaaaaa88888888aaaaaaaa88880000aaaaaaaa00000000aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaa8888aaaa8888aaaa8888aaaa0000
  | 0, 6 => 0xbbbb3333bbbb3333bbbb0000bbbb0000bb33bb33bb33bb33afaf0f0fafaf0f0faaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaa00aa00aaaaaaaaa0a0a0a0
  | 0, 7 => 0xcc88cc88cc00cc00cc00cc00cc00cc00c8c8c8c8c8c8c8c8c8c8c0c0c8c8c0c0c0c0c0c0c0c0c0c0bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbbbbb00000000
  | 0, 8 => 0xcccccccc88888888cccccccc88880000cccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc0000cccc0000cc88cc88cc88cc88
  | 0, 9 => 0xeaeac0c0eaeac0c0e0e0e0e0e0e0e0e0dddddddddddddddddddddddd55555555cccccccccccccccccccccccccccc0000cccccccccc00cc00ccccccccc0c0c0c0
  | 0, 10 => 0xeeeeccccaaaa0000eeeeaaaacccc0000eeee0000eeee0000eecceecceecceecceecceeccaa00aa00ee00ee00ee00ee00ececececececececececa0a0ececa0a0
  | 0, 11 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeee0000eeeeeeeee0e0e0e0eeeeeeeecccccccceeeeeeee00000000eeeeececeeeeececeeeee0e0eeeee0e0eeeecccceeeecccc
  | 0, 12 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f000000000f0f00000f0f00000f0a0f0a0f0a0f0a0f0a0f0a0f000f000f030f030f030f030f000f000f000f000
  | 0, 13 => 0xf8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f8f888888888f8f8f0f0f8f8f0f0f5f5f5f5f5f5f5f5f3f3f3f3f3f3f3f3f3f3f0f0f3f3f0f0f300f300f300f300
  | 0, 14 => 0xfca8fca8fca8fca8fafafafafafafafafafafafa00000000fafaf0f0fafaf0f0fafaf0f0aaaa0000fafa0000fafa0000fa00fa00fa00fa00fa00f000fa00f000
  | 0, 15 => 0xff00ff00ff00ff00ff00ff0000000000ff00f000ff00f000ff000000ff000000fcfcfcfcfcfcfcfcfcfcfcfcccccccccfcf8fcf8fcf8fcf8fcccfcccfcccfccc
  | 1, 0 => 0xffaaffaaff00ff00ffaaffaa00000000ffaa0000ffaa0000ff88ff88ff88ff88ff88ff88ff00ff00ff88ff00ff88ff00ff33ff33ff33ff33ff33ff33ff00ff00
  | 1, 1 => 0xffff3030ffff3030ffff0000ffff0000ffff0000aaaa0000ffff000000000000fff0fff0fff0fff0ffccffccffccffccffccccccffccccccffaaffaaffaaffaa
  | 1, 2 => 0xffffccccccccccccffffaaaaffffaaaaffffaaaa00000000ffff8888ffff8888ffff8888ffff0000ffff888888888888ffff5555ffff5555ffff3333ffff3333
  | 1, 3 => 0xffffffff33003300ffffffff00000000ffffff00ffffff00fffff0f0fffff0f0fffff0f0ffff0000fffff000fffff000ffffccccffffccccffffccccffff0000
  | 1, 4 => 0xffffffffccccccccffffffffcccc0000ffffffffaaaaaaaaffffffffaaaa0000ffffffff88888888ffffffff88880000ffffffff55555555ffffffff33333333
  | 1, 5 => 0xffffffffffff0000ffffffffff00ff00ffffffffff000000fffffffff0f0f0f0fffffffff000f000
  | _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 60
  | 9 => 52
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x7f674b2e2b57f674b31285a67f675a335
  | 5, 0, 0 => 0x9e7f6751262069c7f674b332e67f674b2d260a6009e7f3b26235a67f674b3329600a77f67573359e7f3b3326236ab7f674b33286987f674b332f6a67f674b332b69e7f675a41336997f674b332e69e8e7f3b2b206a77f674b33286987f674b333168e624b33312d6
  | 5, 0, 1 => 0xac7f674b33276977f674b33326009e8e7f67175
  | 6, 0, 0 => 0xa68e7f6733116a98e7f655f4b337007f674b14030169e7f674b332f267009e8e7f664b146009e987f674b1469e8e7f675f2011700a98e7f6533116009e8f7f67331168e7f674b38331179e7f7a674b33267009e8e8767331169e7f674b48332679e7f674b4133297008e7f6733110068e7f673b332d207
  | 6, 0, 1 => 0xa79e8e67524b3379e7f67574b33267009e674b14050369e8e7f7b5f3b337007f674b2d14036009e7f674b30266008e7f6714110168e7f675b4b33117008e674b3315056009e7f674b16146a68e7f675f4b3379e8e7f664b332079e987f674b332079e997f675f413379e7f67583326207009e8e886724116
  | 6, 0, 2 => 0x9e857f67331169e8e7f6d674b337008e7f4b33070068e87674b332d2079e7f674b33260a79e7f674b3c332677f675c4b332d267009e7f6733110269e8e67524b33117009e8e6714110569e8e7f674c4b3379e8e7f675833207008e7f672d14116008e87674b2d146008e7f674b2d256009e7f332611076
  | 6, 0, 3 => 0x9e987f674b331179e8e7f674b3933700a17f674b140369e8e7f674b330a7009e917f67141169e8e7f674b200a79e8e7f674b331b700a68e7f4b330769e7f744b3c33267a79e7f6758332679e7f674b332618700ab987f674b3369e8e7f4e4b45337009e8e7f33110769e8e7f67504b3378e7f67514b332d7
  | 6, 0, 4 => 0x9e8e7f674433207009e8e4b1407056008e7f4b2d140769e7f674b463326700a58e7f672d116009e7f4e4b330369e8e7f674b331d700a18e7f67141169e7f67554b33077a79e8e7f6758337007f67332611016a77f674b4533267008e7f4b14070169e8e7f67473b33700a6997f674b336009e8e7f6733126
  | 6, 0, 5 => 0x9e7f674b332a69e8e7f674833207008e7f673311016009e857f4b33076009e8e8067331168e87674b332d1179e8e7f674b331f79e7f67554b33017009e8e7f4e33116007f674b2d26216009e8e7f67330c69e7f67554b3b337009e67332611056007f67332d261160087674b332d2669e967f674b26117
  | 6, 0, 6 => 0xab8e7e6733116009e7f726733116009e8e7f744b1469e8e7f6c4b33207008e867f6733116009e917f4b140769e7f744b3b33267009e8e673311056009e8e7f69331169e7f744b3326207008e7f67332d116009e7f4b3326066009e8e716733116ac9e8e7f4e4b3379e7f674b4a33267009e7f744b26146
  | 6, 0, 7 => 0xa28e7f674b33207009e4b332607056007f4b332d26076009e917f6733116a49e7f67584b3379e9b7f674b332079e947f674b331a7008e7f67564b336a79e7f67554b337008e674b14050169e8e7f744b3320700a18e7f4b140769e8e7f675f4b297007f4b332607016009e9b7f674b1469e987f674b33247
  | 6, 0, 8 => 0x9e7f4b343326600a87f674b3303600a18e7f67331169e8e7f77674b337a79e7f744b33267009e674b3305026008e7f6738331169e8e7f4b3b332378e7f675c332d2079e8e7f674b332779e8e67524b45337008e7f674b151469e7f674b33261179e7f67554b3311700a17f674b33036009e7f675f20036
  | 6, 0, 9 => 0x9e67524b330369e8e7f673d3311700a88e7f67331169e9c8e7f675f207009e9c7f643311600a78e7f6745146008e7f675b331169e9c8e7f3b332079e7f744b33261179e8e7f6f4b331979e8e7f67534b3379e857f7b674b3379e8e7f675d4b3379e7f7b4b3b33267009e7f73674b33600917f674b14016
  | 6, 0, 10 => 0xac9e8e67524b337008e7f4e4b330169e8e7f7b3b331479e8e7f764b2111700674b332605016009e8e6752331169e8e7f674933207009e8d7f67331169e997f6741331479e8e7f67594b337a78e7f6745332079e8e82674b332079e7f673b33262077f67584b332d267009e7f3311070369e9c7f645f4b337
  | 6, 0, 11 => 0x9e987f67331169e8e7f674b2b207009e7f6726141169e7f744b332b2679e8e7f675f4b327009e9d7c67331169e8e7f4e4b413379e8e7f674b3a0a78e7f674b453331700a18e7f4b33076009e8e7f5f200769e8e7f675141337007f674b33261569e7f674b332b2678e7f67584b332d78e87674b33312d7
  | 6, 0, 12 => 0x9e8e83674b33207009e8e7f67330e69e7f674b2621207008e7f674b14006009e7f673316116ac8c7f674b332079e7f67514b332678e7f75674b33117009e7f674b1403600a77f6745332668e7f674b3f332d79e987f675f4b337958e7f674b33117007f6733110301600ac8c7f674b146009e8e7f6633116
  | 6, 0, 13 => 0x8e7f624b332d600a68e7f674b1469e998e7f6754337009e997f67411469e8e87674b332079e7f675c4b33267008e8767332d11600a98e7f654b146009e907f67330f6009e8e7f6714116009e8e87674b146009e967f6726116009e673311050367f674b33322d267009e8d7f4b33076007f67332d11036
  | 6, 0, 14 => 0xa18e7f674b41337a18e7f7b674b337009e7f4b26140769e8e8c7f4e4b3379e8e7f7b3b332079e8e7f674b31207a68e7f674b3b3379e8e7f4e4b33037a68e7f674b33207009e8e7d6733116009e8e7f7b3b1469e7f67554b45337a98e7f654b33207008e7f675f200169e7f744b332621700ac977f674b336
  | 6, 0, 15 => 0x7f674b3326006009e4b3307050369e8e7f674b35337007f4b332d07036008e7f3311070169e8e7f674b332279e978e7f675f337009e7f4b3316076008e67524b33016009e8e7f6133116009e7f674b14026009e7f674b332869e8e7f673d331378e7f674b332f2d78e7f674b2d26217007f4b330703016
  | 6, 1, 0 => 0x9e8e7f7a675f3378e7f674b332d0a7009e7f7b3b332669e8e8a7b604b3379e8e67524b41337009e8e8167330d6009e8e33110705600a69c7f674b336008e7f332d1107600a97f654b33266009e8e7f3b33236009e7f673326116009e7f675533116009e8e7f63331169e7f674b41332b7009e8e7f4b14076
  | 6, 1, 1 => 0x8e7f664b332d6007f674b33160169e8e7f674b331e78e7f674b332d1879e8e7f675f20037a47f674b332d2679e7f73674b332679e7f674b4333267a38e7f674b331c79e8e7f7b3b331178e7f674b39332d7009e8e7f6733116007f674b2614016009e7f67574b336009e7f7433261169e7f674b3733267
  | 6, 1, 2 => 0x9e7f4b332607600674b332d05036008e67331105016009e7f554b330769e8e7f6e4b33207007f674b332d166009e9b7f67331167f674b3b332d267009e8e7f76211169e8e7f675133207008e7f674b14016009e8e7f74331169e998e7f4e4b33700674b330503016009e98674b330569e937f674b33207
  | 6, 1, 3 => 0x9e7f674f4b332678e7f674b332d087009e7f6714110368e87674b3f332d7008e7f6733151169e8e8c67524b337008e67332d11056009e8e7f673a0a600a7987f674b3369e8e67524b330379e7f674b33292679e8e7f675c332078e7f674b49332d79e7f674b33260979e8e7f4e4b330179e9b7f675f4b337
  | 6, 1, 4 => 0x9e8e7f674f4b337008e87624b332d6a79e8e7f4e4b33700a49e7f744b336a77f674b332d267008e7f756733116a79e8e7f67513379e8e7f674d3b3379e7f674b3326237a99e7f67554b337009e8e7f403307600958e7f67331169e8e7f79674033700aa8e7f67331169e8e7f675f20187ac9e7f67584b337
  | 6, 1, 5 => 0x9e9a7f67331169e7f674b3330267a18e7f674b3b3379e8e7f6f3b33207a68e7f674b33217008e674b332d046008e4b3307050169e8e7f4e4b33117a1998e7f674b3379e987f674b331477f674b332d26117008e7f674b332e6007f674b3326016007f67554b33016a78e7f675f45337009e8e7f6a330b6
  | 6, 1, 6 => 0x8e7f674b45332f79e7f6765554b3379e8e7f675e4b337009e8e7f6733136009e7f4b1407036009e74704b332669e8e7f675f4a3378e7f674b332d1179e8e7f675a4b337007f744b33260169e8e71674b331179e7f7b67554b3379e8e7f6f675f207008e4b332d07056009e9c7f644b1469e8e7f675f20017
  | 6, 1, 7 => 0xa08e7f6733106009f8e7f6733116009e8e7f675f186009e7f6736331169e8d7f674b3b33700ac8c7f6733116008c7f674b33326007f674b33030069e928e7f674b337009e8e7f14110769e8e7f6743332079e998e67524b337007f744b332d2669e8e7f6754453379e8e7f4b3b332b79e9c7f644b33207
  | 6, 1, 8 => 0x9e7f674b26236009e8e8b60331169e7f674b3332267009e7f6733110369e8e7f7b6740337ac8c7f675f4b3379e8e67524b33017009e8e686733116
  | 7, 0, 0 => 0xac9e8e7f675f4b3389e8e7f674b33201889e948e7f674b3320800ac9e8e7f6733117009e8e7f674b33327009e8e7f675f331179e8e847f674b33208008e7f674b3324017009e7f674b3e3303700009e917f674b336009e8e7f674b44337009e8e7f673311107009e8e7f674b332c700ab9e8e7f6733117009e7f675f4b3303700a09e8e7f6733117
  | 7, 0, 1 => 0x9e8e7f674b33141189e8e8c7f674b33118009e8e7f673326117009e8e7f674b14077a59e8e7f674b3b3389e9c8e7f675f4b3389e8e7f7c674b33118009e8e7f7a674b3379e8e7f674b33110380000a18e7f674b33600009e8e7f675f206009e8e7f673e33117009e9c8e7f6733117009e7f67604b33037009e8e7f674b48337a79e8e7f674b33148
  | 7, 0, 2 => 0x9e998e7f674b33208009e8e7f674b3b147009e8e7f674b40337009e8e7f674b20147009e8e7f674b3d337008e7f674b33210170000a88e7f674b3369e8e7f674b332007800009e9c7f644b33600008e7f675b4b336009e8e7f7e6733117008e7f67644b33017009e8e7f676033117009e8e7f674b332f7009e998e7f674b1479e8e7f674b33110b8
  | 7, 0, 3 => 0x9e8e7f674b4133218009e8e7f674b2d1479e8e7f6f674b332089e8e7f674b33110a800009e8e7f33110769e8e7f674b332001800009e8e67524b336008e7f674b332d2179e8e7f674b3b3320800009e8d7f674b33600ab9e8e7f4b330779e968e7f674b33118008e7f67644b332d7009e8e7f674b1401700009e7f4b33070369e8e7f674b33110d8
  | 7, 0, 4 => 0x9e8e7f664b33600009e987f674b336009e9c8e7f4b3b33700009e7f674b2614600a79e8e7f674b147009e7f674b332607700009e9d7c674b336009e8e7f674b3318700a49e7f674b33267009e8e7f4b3326077a59e8e7f674b33118009e8e674b45330579e8e7f674b332d208009e8e7f674b330a7008e7f675c4b332d7009e8e7f5f4b33077
  | 7, 0, 5 => 0x9e7f674b3326017a39e8e7f674b3320800009e7f674b33166009e7f674b3b33267009e7f674b3326207009e8e8a7f6733117a79e8e7f674b3b3389e998e7f674b33118a79e8e7f674b33208009e8e7f674b14117a99e8e7f675f4b3389e8e7f674b331107800007f674b33030169e8e887f674b3311800a99e8e7f6733117009e997f674b33267
  | 7, 0, 6 => 0x9e918e7f674b1479e8e7f674b331101800ab8e7f674b332d79e8e7f67644b33148008e7f675f4b3301700009e8e7f674b146009e8e7f674b493379e8e7f674b3b331189e8e7f674b33201189e8e7f6a674b3311800009e967f674b26600009e674b330503600a19e8e7f674b14700007f674b332d03600008e7f67331101600a78e7f674b45337
  | 7, 0, 7 => 0x9e8e7f676533117008e7f67604b330179e8e7f675f4b413389e8e7f7b675f4b338009e8e7f674b4a33700009e8e7d674b336008e7f674b33260179e8e7f674b332d118009e8e7f674133117009e8e7f7b6733117008e7f674b3e33017009e8e7f674b3320700009e8e67331105600008e7f67332d116009e7f674b332d26700008e87674b332d6
  | 7, 0, 8 => 0x9e998e7f674b33248009e7f674b33261179e8e817f674b33118a79e8e7f674b3311800ab9e8e67604b337009e8e8a7f4b330779e8e7f674b33110f89e8e8b7f674b3320800a79e7f674b332679e8e7f674b4533148008e7f674b332d26700ab9e8e674b3e337009e8e7f6b674b1479e8e7f67655f4b338009e9c8e674b33057009e8e8b7f674b147
  | 7, 0, 9 => 0x9e8e7f673314117009e8e8c7f6733117009e8e7f674b33257009e8e7f7c6733117009e8e7f67644b147009e8e7f673311037009e8e7f4b4133077009e8e7f674b3311700009e8e4b330705600008e7f4b332d076009e7f674b331403700009e7f674b3326600009e7f67554b33600009e8e7f634b336a59e8e7f67644b33800008e7f4b3307016
  | 7, 0, 10 => 0x9e9c8e7f674b331489e8e7f674b3321208009e8e7f6733110d700009e8e7f674033600009e8e7f673d336ac9e8e7f674b33148009e8e7f7b4b3b3379e8e7f67644b332089e8e8c7f675f4b33800009e8e7f674b336009e8e7f674b2114700009e7f744b33266009e997f674b41337009e8e7f67544b337009e8e7f6733110b79e8e7f675f4b33038
  | 7, 0, 11 => 0x8e7f674b413301700a59e7f674b330379e8e7f674b33241189e8e7f674b453320800008e674b33050169e8e8a7f7b674b338009e9d8e7f674b14700009e9b7f674b336009e8e7f6733110a7008e8a7f674b332d700009e8e7f764b216009e8e7f674b45147009e8e7f673b3320700009e8e7f744b336009e968e7f67331179e8e8b7f674b33118
  | 7, 0, 12 => 0xaa8e7f674b3369e8e7f76674b33118009e7f674b3326217a79e8e7f674b33218009e8e8a674b3e337009e8e7b674b33057008e7f674b41332d700009e7f674b14036009e8e7f4b3314077a79e8e7f67644b33800a59e8e7f673311700008e7f674b3315600008e674b332d056009e8e7f674b332b7009e8e7f674d4b1479e9d8e7f674b33208
  | 7, 0, 13 => 0x9e998e7f675f4b3389e8e7f674b3a33118ab9e8e7f674b3320800008e7f75674b3369e8e7f675f4b330789e8e7f674b3321118009e998e7f6733117009e8e8a67604b33700009e8e7f6714116009e7f674b3b33037009e7f674b3320037009e8e7f6733110770000958e7f674b336009e8e887f67331179e8e7f67644b3311800ab9e8e7f674b147
  | 7, 0, 14 => 0x9e8e7f674b423379e8e7f675f4b33018ac9e8e7f674b332089e998e7f674b3e338a99e8e7f674b331489e8e7f675f4b3b338009e7f674b4533267009e9c8e7f674b147009e8e7f673311017009e8e7f67514b337009e8e7f673b3311700ab8e7f674b45337009e8e7f673320117009e8e7f6a673311700ac9e8e7f674b1470000a78e7f6745336
  | 7, 0, 15 => 0x9e8e887f4b3307700a79e7f674b3303700a59e8e7f4b330779e8e7f674b3b332689e8e7f674b332620800009e9a7f674b336008e7f674b33140179e9d8e7f674b33118009e8e7f78674b337009e8e7f675c4b337008e7f7c674b33017009e8e7f67332d1179e9c8e7f674b33208009e8e7f674b333179e8e7f674b4533118009e8e7f674b26147
  | 7, 1, 0 => 0x9e8e7f67654b33148a79e8e7f675f4b338ab9e8e7f674b331180000ac8c7f674b33600009e7f673326116a09e8e7f674b33118009e8e817f673311700a79e8e7f67331179e8e7f674b3311058009e8e7f674d4b337009e7f674b33110379e8e7f674b41331489e8e7f7b674b3314800009e8e7f4b14076009e8e7f6733110f79e908e7f674b33118
  | 7, 1, 1 => 0x9e8e7f674b3e331180000a98e7f654b3369e9c8e7f674b33118a79e8e7f674b3326800009e8e7f673311600009e8e87674b336ac9e8e7f674b33118009e9c7f674b33267009e9c8e7f604b3379e8e7f675f4b3311800008e7f674b3300600009e8e8b604b33600ac9e7f674b3326700009e7f674b330369e8e7f674b3311108009e8e7f4b3320077
  | 7, 1, 2 => 0x9e8e8a7f674b33208009e8e8b7f6733117a59e8e7f674b4133800008e7f674b14016a99e8e7f674b3320800009e8e7f7b3b3369e8e7f7e674b331189e8e7f67604b33118009e8e8a7f674b14700009e8e88674b2460000a68e7f674b3369e8e7f674b332611800009e997f674133600a99e8e7f674b1479e8e7f674b4533248009e8e7f675f4b207
  | 7, 1, 3 => 0x9e8e7f7b674b1479e8e7f674b33201a8009e8e7f4b3311077009e998e674b330579e8e887f7b674b33800009e8e674b1405600008e7f674b2d146009e7f674b3324037008e7f674b3b330179e8e8c7f674b33148008e7f674b332001700009e7f4b332607600a79e8e7f4b330779e8e7f674b33201989e8e7f674b3314038009e8e7f674b43337
  | 7, 1, 4 => 0x9e8e7f67654b33208009e8e7f674b332979e8e7f674b413b3389e8e7f674b413320800009e8e7f4b330769e8e7f7b674b33208009e8e7f67654b147009e8e897f674b337009e7f74674b3326700009e857f674b336009e8e674b3320057008e7f674b3b332d7009e8e7f673324117008e7f674b332d20700009e7f674b33026009e8e7f674b41147
  | 7, 1, 5 => 0x9e8e7f674b33237009e8e7f673a331179e8e8a7f674b331180000a18e7f674b14600007f674b3326016009e8e7f6733211179e8e7f67645f4b338a99e8e7f674b33118009e8e7f676433117009e8e7f766733117009e7f67584b3326700009e917f674b14600009e8e8a673e336009e7f674b3321037009e8e674b332d05700a99e7f674b33267
  | 7, 1, 6 => 0x8e7f674b332d117009e8e8c7f674b14700008e7f674b33016009e7f7b674b33267009e8e7f7b604b3379e8e7f674b3314078a79e8e7f674b4133800009e8e7f4e4b336009e8e7f674b1403700009e674b332605600007f674b332d266009e9c7f674b4133700a78e7f674b332d7009e8e7f67584b337008e7f674b33110170000a58e7f674b2d6
  | 7, 1, 7 => 0x9e8e7f674b331401800009e8e674b3305600008e7f674b332d69e8e7f674b3b331489e8e8c7f674b3320800009e8e71674b336009e7f67654b332679e8e7f674b41331189e8e7f7b674b33118009e9d8e7f67331179e8e7f675f4b453389e8e7f674b3320038009e8e674b33110579e8e7f674b33262189e998e7f674b33148009e8e7f674533117
  | 7, 1, 8 => 0x9e978e7f674b337009e8e7f67331105700009e7f673311036008e877f674b332d70000ab8e7e674b336009e8e7f674b47337009e908e7f673311700009e7f72674b33600008e867f674b3369e8e7f674b453e3389e8e7f67654b331189e8e7f674b33201c8009e8e7f674b33307
  | 8, 0, 0 => 0x9e7f674b33266a79e8e7f674b3379e8e7f674b332d79e8e7f674b330179e8e7f674b3b3379e8e7f674b332079e998e7f674b337009e8e7f674b1469e8e7f674b330779e8e887f674b337a59e8e7f674b3379e968e7f674b3379e8e7f674b331479e8e8c7f674b3379e8e7f7c674b3379e8e7f674b33037
  | 8, 0, 1 => 0x9e9c8e7f674b337ac9e8e7f674b3379e8e7f675f4b337009e8e7f6733116ab9e8e7f674b3379e8e7f674b33057009e7f674b330369e9d8e7f674b3379e8e7f674b453379e8e7f674b332179e8e7f67644b3379e8e7f76674b3379e8e7f674b332479e8e8b7f674b337009e8e7f674b3369e8e7f674b33117
  | 8, 0, 2 => 0x9e8e7f67654b3379e8e7f674b413379e8e7f7b674b337009e8e674b33056008e7f674b332d6008e7f674b330169e8e8a7f674b337a99e8e7f674b337009e8e7f4b330769e8e7f7e674b3379e8e7f67604b3379e8e7f674b332679e8e7f674b3e337
  | 9, 0, 0 => 0x9e8e7f674b336
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe33e3ce0f3f03000e33e3ce083f030001f01fc1ff00ff0001f01e01ff00ff00000fffc000ffff000000e1c0003bef000000003fffffff0000000000773bef
  | 0, 1 => 0x3250003277000000320ce1f277c30c00320ce03200c30000304ce5f077c30c00304c043070c00c000000e1c077030c00325ce5f200c30c00325c043277c30c
  | 0, 2 => 0xda3fbcdff071c003fffffff88ffff003fff1e3fffffff003fff1e3f88c410003e7fe7fe7fc70c0033fcfff3ffc31c00325ce5f277c30c00325ce5c0000000
  | 0, 3 => 0x380000000000000000e000000000000000000000000000003800000000000000000000000000000000e0003fffffffffc71c
  | 0, 4 => 0x38e30000000000770000000000e000003be3000000e000003b0000000000007038ef00000000000038e300000000007000ec00000000000038e3
  | 0, 5 => 0xe1c00038e3000000e1c0000000000000e1c0000000000000e000773b0000000000007700ec000000000077000000000000007738e30000000000770000
  | 0, 6 => 0x325ce5f277c30c003250003277000000325ce5f277fb0c000e33e3ce7f3f03000000e1c0773bef000000e1c0770000000000e1c0003b00000000e1c07000ec
  | 0, 7 => 0xc03000c003c00000c03000c003c0000018018018038f300018018018000f000018018018000f000325ce5f277fbef00325ce5f277c30c00325ce5c0000000
  | 0, 8 => 0xda31a000038e3000da31a00000000000da31a00000000000da3000d883c00000da0180d8800f0000da0000d8838e3000da0000d880000000c03000c003ce3
  | 0, 9 => 0x1801801f700f00001801801f000fc003fff1e3f88fcf3003fff1e3f88c410000da31a0d883cf3000da31a0d880000000da31a0c003c00000da31a018000f0
  | 0, 10 => 0xda31a00770000000da0e1cd880000000da0000dff0000000da3fa0d883ff3000da3fa00003b00000c03e00c003f00000da31a0df83cff000da0000df800ec
  | 0, 11 => 0xda3fbcdff3fff000da3fbcdff0000000da3fbc1f000fc000da3fbcd883cf3000da3fbc0000000000da31a0dff3cff000da0180dff00fc000da31a0dff3cf3
  | 0, 12 => 0x31cc1c31f0c0fc0031cc1c3000c0000031cc1c000000000031c00031f0000000300c003070c0ec00300c003000c00000304c043070c00c00300c003000c000
  | 0, 13 => 0x31cc1c31f0f8ff0031cc1c31f0c0fc0031cc1c000038e30031cc1c31f0c0fc003fff1e3ff8c4fc0033dcfdf3f7c3fc0033dc1c33f7c0fc00320ce03200c300
  | 0, 14 => 0x3c0f003c70fcef0031ccfdf1f7fbff0031ccfdc00000000031cc1c31f7c0fc0031cc1c007700000031c00031f7000000300ce03000fb0000300c003000c000
  | 0, 15 => 0x3e0fe03e00ff00003e0fe000000000003e0c003e00c000003e00003e000000003def1e3df8fcff003def1e0d883cf3003dcf1c3df0fcff003daf1a3d88fcf3
  | 1, 0 => 0x3e0fe1fe00ff00003e0fe1c0000000003e00003e770000003e0fe03e00ffe3003e0fe03e00ff00003e0fe03e00ff00003e5fe5fe77ff0c003e5fe5fe00ff00
  | 1, 1 => 0x3ffc043fffc00c003ff0003fff0000003ff00000770000003ff00000000000003fcffc3ff0fffc003faffa3f88fff3003fa31a3f883cf3003e0fe1fe77ffef
  | 1, 2 => 0x3ff31a0d883cf3003ff0e1ffff3bef003ff0e1c0000000003ff0003fff38e3003ff0003fff0000003ff000000038e3003fff1e3fffc410003ffce5ffffc30c
  | 1, 3 => 0x3ffffff200c300003fffffc0000000003fffe03fffff00003ffc1c3fffc0fc003ffc1c3fff0000003ffc003fffc000003ff31a3fff3cf3003ff31a3fff0000
  | 1, 4 => 0x3fffffcd883cf3003fffffcd880000003fffffc0773bef003fffffc0770000003fffffc00038e3003fffffc0000000003fffffff88c410003ffffff277c30c
  | 1, 5 => 0x3fffffffff0000003ffffffe00ff00003ffffffe000000003ffffff1f0c0fc003ffffff000c000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x631a3460f320300000122400020020000f00fc0dd00cb000000000099004100000f7ec000edbe0000056ec00069ae000000003fbbdf750000000016bb5b65
  | 0, 1 => 0x12508112660200001254c59266430c001204c012224304001254c59266430c001044449060410c001254c59266430c000004448000410c0000000012224304
  | 0, 2 => 0x3b5ed5bb66c71c00290f7ee900edbe00290a103fbbdf7500290a1029008410001254c59266430c001254c59266430c001254c59266430c001254c580440008
  | 0, 3 => 0x4a12a449930c30004a12a440038a20004a12a409028e20004a12a400020820004a120049938610004a0000499104100008008009008e0003b5ed5bb66c71c
  | 0, 4 => 0x16f1ab44dd38e30016f08116ff12410016a5ea56bb7be7001605e016227b240014e56ed4f979ef0014e56ec4d938eb0010c44c90f049ec0004a12a449938e3
  | 0, 5 => 0x16f5efc4dd38eb0016f5efc4dd30cb0016f5efc044208a0016f5e116ff7b650016f4cd96ff5bed0016f4cd96ff12c90016f1ab56ff3ae30016f1ab56ff32c3
  | 0, 6 => 0x16f4c596ff534d0016f08116ff1241001655e596667b2c0016f1a356ff32430016f5efd6ff7bef0016f5efd6ff32cb0016f5efd6667bae0016f5efd0f469ee
  | 0, 7 => 0x2dab3a6d00bcb2002d0b302d00bc30002dab3a6d99bcf3002daa182d999cf100298a1829908cf00016f5efd6ff7bef0016f5efd266638e0016f5efc044208a
  | 0, 8 => 0x2dab3a449938e3002dab3a449930c3002dab3a40002082002dab302d99bc71002daa182d999cf1002da12a6d9938e3002da0002d991041002dab3a6d99bcf3
  | 0, 9 => 0x3ffa993fff9ef10039ce5cb9f0cdfc002dab3a6d99bcf3002dab3a6900a492002dab3a6d99bcf3002dab3a6d9930c3002dab3a6d00bcb2002dab3a6990acf2
  | 0, 10 => 0x3ffbbb56ff32c3003ff5efeddd30cb003ff0813fff1241003faffa7fbbfff7003faffa56227ba6003f0ff03f22ff34003def7efdf9fdff003de44cbdf959ed
  | 0, 11 => 0x3fffffffffffff003fffffffff32cb003ffffff9f4edfe003fffffedddbcfb003fffffc044208a003fffffffffffff003ffeddbfffdffd003ffbbb7fffbef3
  | 0, 12 => 0x39ce5cb9f0cdfc0039ce5cb960cdbc0039ce5c804000880039c00039f000400039ce5cb9f0cdfc0039ce5cb960cdbc00394e54b960cd3c00390e503920cd34
  | 0, 13 => 0x3def7efdf9fdff003def7ef9f0edfe003def7ec4d938eb003dee5cbdf9ddfd0039ce5cb9f0cdfc003bdeddbbf6cffc003bdeddbbf6cffc003b0ed03b22cf34
  | 0, 14 => 0x3def7efdf9fdff003fffffffffffff003fffffc044208a003ffeddbfffdffd003ffedd96ff12c9003ff0813fff1241003f0ff03f22ff34003f0ed03f22df34
  | 0, 15 => 0x3f0ff03f22ff34003f0ff000002000003f0ed03f22df34003f00803f221200003def7efdf9fdff003def7eedd9bcfb003def7efdf9fdff003daf7a7db9fdf7
  | 1, 0 => 0x3fffffff66ffbe003fffffc044208a003ff0813fff1241003faffa7fbbfff7003faffa7f22ffb6003faff03fbbff75003f5ff5bf66ff3c003f5ff5bf66ff3c
  | 1, 1 => 0x3ff4c5bfff534d003ff0813fff1241003ff08116ff1241003ff08100440000003fcffcbff2fffc003faffa7fbbfff7003fabba7fbbbef3003fffffffffffff
  | 1, 2 => 0x3ffbbb6dddbcf3003ff5efffff7bef003ff5efc044208a003ff1ab7fff3ae3003ff1ab7fff32c3003ff1ab44dd38e3003ffa913fff9651003ff4c5bfff534d
  | 1, 3 => 0x3fffffd266638e003fffffc044208a003ffff13fffff75003ffeddbfffdffd003ffeddbfff12c9003ffed13fffdf75003ffbbb7fffbef3003ffbbb7fff32c3
  | 1, 4 => 0x3fffffedddbcfb003fffffeddd30cb003fffffd6ff7bef003fffffd6ff32cb003fffffc4dd38eb003fffffc4dd30cb003fffffe944a49a003fffffd266638e
  | 1, 5 => 0x3fffffffff32cb003fffffff66ffbe003fffffff66328a003ffffff9f4edfe003ffffff964edbe
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 173 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 16 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_16 : ∀ i, 16 ≤ i → i < 32 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 16 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_32 : ∀ i, 32 ≤ i → i < 48 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 32 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_48 : ∀ i, 48 ≤ i → i < 64 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 48 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_64 : ∀ i, 64 ≤ i → i < 80 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 64 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_80 : ∀ i, 80 ≤ i → i < 96 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 80 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_96 : ∀ i, 96 ≤ i → i < 112 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 96 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_112 : ∀ i, 112 ≤ i → i < 128 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 112 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_128 : ∀ i, 128 ≤ i → i < 144 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 128 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_144 : ∀ i, 144 ≤ i → i < 160 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 144 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_160 : ∀ i, 160 ≤ i → i < 173 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 13 160 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 173 → wireDOK i = true := (range_split (range_split (range_split wireD_ok_all_0 wireD_ok_all_16) (range_split wireD_ok_all_32 (range_split wireD_ok_all_48 wireD_ok_all_64))) (range_split (range_split wireD_ok_all_80 (range_split wireD_ok_all_96 wireD_ok_all_112)) (range_split wireD_ok_all_128 (range_split wireD_ok_all_144 wireD_ok_all_160))))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 173 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 173 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 92
  | 6 => 1656
  | 7 => 1293
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x5256d7e0224bc509
  | 5, 0 => 0x9c866d3898724214933199a98d3632878b6a1b078b2408e887272a00865ed29f84d015167b5098007a90e3df76306e19743becd06fbc920e6b1ebae069904ec966955d76640a19726291f1d061c51f9f58a0e65f561a377f4fb597674eedb6154cec83cc4bdc9ac34a14f84447ab45794656788c43fa2d5e41677f8740a295a03fead4753f5c77313d12fa4239f7a13939062e8638e0967e380d461836e6096932c5cb98313fb50130749ce42f4a7af72eb9ca512e88e7c02d8e9ce625dc51ad238e1c6822cac82b212c220720796e791dad9b001bd7a2c31b8989a61971d95115aeb66a09e230ee0784ed88053020e70335b1fa030d35bc02b63eae02096b2e
  | 5, 1 => 0xff49e5b7f376a076f29eb3d3f26702c1f23e62def0ef5a01ef564dc4ebe565e3ebdd0b4ee9d243d8e31e928ce2d0e57edc811d7bd738b75cd4241a78c8ed1d73c2c750b6b8c546d3b37e6b67b2e3b875ae1d7e08ac6f5e3babf37c0ca6b72a23a2aec48fa1b934569ee89e0e9ebcd55c
  | 6, 0 => 0xb9e8c080b6a0d9f0ac0be340a87f8750a2d480b0a183fcf09ca1cde099deaf4096699dc094b9571094b711c08d38c96088761bb0869cb9a082a1dbb0828fed708024c2607f8a01807c8d1c2074491b0070b6e270709636c06939a870686757b0670b57b0661f08106487f4b0630021d06057a0605e4af2405d2cb950584e5c60573298d0567fa51055fb02704dab32c04b979610496165b046755160436b1710400d1a603ed92a803ea3e7403a5f4b30344a8e5033c60d90334891e032ad7b002dca5f102d338cd027b432e026419aa024b5a41022760e60220bdc801a61b810167dd2501271ba700ae95180084b00c007991eb00629d2d0010041b0002bd31
  | 6, 1 => 0x170095b516f1fadc16b9f9ab169aceab169411ed167b58e81658ec5615f9d19d15df609015b01190159b56a61593a710153315f2152043ac14df93dc14a46d6214a1cfb5147b670914790aab143df38c141a49b213ec0a33131b184412852e7c126c23b31264f2e01256674712235b8f120456091174330311418fe41138b0dd10f9c29310c84f09103b60050fcd5abd0f8e768b0f47525b0edcd7070ed48efb0eccb7400ec0b7fc0ea563de0e905b7d0e8e44ca0e4c86550e4258b60e0b84730dda55010dd0f89d0db23d760d8687440d8147990d3a262d0d23ea8c0d17b2ad0d0593ff0cbf98d00cb543b20c8ba8530c28117e0c1f09b30bf759b40bac8394
  | 6, 2 => 0x2137771721237ca42108261520bc5fa22083b789205e88a120583cea20512ac52039fdd72014b884201138cd1fe31a881fce16b31fbbaa661fa3ca1c1f09d1041e90186f1e6e87f31e2f7dc81e0807f01dc6c29f1db48e521d9638b71d815c911d3625b71d2407091d134ea11cb356241c91f0b51c8ea6f71c73d9f31c3932451bdb1f341bd38e271b8989a61b7184981b6588df1b30be7f1b0c122d1b086a1c1af080381ae554351ad576b71a4bbb151a3f93451a30dd4d1a181d6d19c2d80519b9c868198da03b196a6d8118e0f11418cdc6c018bc18ae187627b3186943d4185e1bcc185ae1601846813e17c9dcd9179867521796a8071783d36c176d5267
  | 6, 3 => 0x2ea15e5e2e90eb9c2d8bbf992cfda1512cfd4cb22c6bcc602c548dc42c3a514c2c285d1e2bc4046a2ba6e0212b55b7142b18f9ec2aaf4fd82a6538b32a6115a22a0377f129f7564d29c9f84529676491293e105d293b7e3b28bcab8d28adde4d2880e0ed2846f40828318577282d8061281da14c280c081527f773d827bf8f0327a44836279dd74926e898b526804281264570c02613f5a2260bcdd724946f0f24653b3f2457de7a244f7a0a242a74e02425eb722425c477241f0d4c241e2e53241418ae23bab69823a8da942380f57223715109236611f722abcb44225902f922488b21223769d321f3924f21d6d25821cfe53d216845b421562917215309fc
  | 6, 4 => 0x3893beba388ed1743839e43037f78b6937a5ab2f376907f136e504ff368f5c033664ee0d3664453f364d3cf43645cdbc361a875c35d892fa35652e67353cf1b335389f9734cfa5e034bd92e3348fa1843462b55c34493dfd34120c2a33d8322e33bf6f8233b5a960339bda723380e31e334f6f943331c9d2332ee49d332b6cf032be679b32b9d01932a1551e325efc5732008a2931ef11e031bfd6e131be3162319aa21e31810abe31747fcf31701ec53157e380312ec51631177c4e30f28d12306db3a43037a380302571b63023b7ec300c253e2ffd69612ff00c9c2fcb51632fb65c752f57be142f52df4e2f364e4c2f04aef82ef501342edd7aa82ec2c017
  | 6, 5 => 0x405380cd3fd129013f9e967e3f7152583f47c0483f313b653ef2c9303e9204e53e66eb7f3e51fe3b3e4fe5173e435d163e4085f23e40098c3e354ada3df2e6453dded5bf3dd6037f3dc1ee473d927cff3d32d0403d277efd3cc98e253cc6935d3cc208833cc117773ca49d893c904c443c7ebbf73c5f093f3c54033b3c2865463c153f903c0869fc3be89f973bda66c43bbd9fd83b5bc3b43b58f2743b41294f3b0fb5c53ac456db3aa470753aa265f23a8996473a8916763a728eb63a6071293a5372933a4153e53a36cad539f0094b39ce972939b4cbbf39ac62e4397b55ce395f96ae395c8367395780d439385a32390d0b5438f32a2038f0c1d438d2815e
  | 6, 6 => 0x47a969a647989971477294e6474acab54730886946ccc4df46a5a3af46a31a044698bcb646548687465237e9463514bc462ac2114625c7c74621c46945eb319d45e12de845d9748645d63c9845cc3817455cdf53455b3336453795324514c0b444efaef644e3171544cf160c44aa6f93448b5842447f138f4479af274421a80f43f41d39438ad9ee4384a1874376329d43536f27433fa33f43358d1543174d5443063dc342f438a742d567a842bfc82842ba4fb14298d5fc42856e2f42676272425715cb421efd3341df900c41a08be9419d37454197cdb1418491fc417ae7e74171117d40ffb32940eb368140d7019140d54bdf40ccd7814077f310406a66ed
  | 6, 7 => 0x4fd63c634fce462c4fc4320d4f87fa2d4f2308104f1d7d8f4f11fa5e4ed591294e8cc40d4e7332bc4e455e984e3913c14e31041e4e270ff14e05424a4df6d1214daa25224d5a0a504d3c625a4d3121334d121f5c4ce69ba94caedb654c9ed9d94c8b8f134c8364a34c6505a34c3ac3c24c24813e4c02950f4bce85a34baaa6664b8a8e374b8302974b3f93de4b2f84724b0a2f084ae0c4aa4ad910d74ac694f44aa656694aa208154a6005a64a5fe4354a4282984a2738a54a2198354a06e32449ee7a49499b5245498b146749731863496f5b494965d1f749473550490ec1af4904ab3748ef7a5e48bcadee488a0ee24877f1a94858573a48240f1848136971
  | 6, 8 => 0x5a2cc3f45a1734ea59f9116059cbf0e059b5c8c6597165865958dade595870de58d7e68458c94f5558bcfd2358443b1757e5f938572807ea56c1f2db56b21c8456b1551d569ced415695158656803d4a562c12685625d2475618a06b559b09525500dccb54f2320954bb116254a4efa7546ea098545424d354127610540f9d76540d75f753e2635153e2256953ac12f05353ff02534bec195344c02b531098e052d861ad52b64cc852b46d8b52862178528490675270f6e45264f301524746bc5222ed67521f743d5203ea7051fe03165169512f516453ce5148472e50fcb6f250ebe3bd50c2422750c1a5e050a2e52b502599395015e3965011dd49500d7a31
  | 6, 9 => 0x61e2833e61c51f9f61bad42a615159d7611c271760ce7e4960c8f9b360c081b7607e89b76071bfa96061a65e60566de56014a9d0600b42b26006ceba5fdd15045fae7b465f8be16a5f734c1e5f726dc35f6310e05f3c4a0f5f16df6a5ebfc50c5eb20b5c5ea1e8b45e7bfcba5e71f8f65e656a0e5e4217635e24e8325e214a9c5e02f9755df820a75df5006b5df298bb5dd5ab705d9e8de65d89a8245d6eca4c5d3edab75d3855575d03b9ec5cf2b5ff5cc7f3d45cb8336e5c8e9f345bd9c77f5b8cb8bc5b7342755b5840ee5b3254e55b2fc81f5b27aa8e5b0742dd5ab5abb15ab2002b5aae2ecd5aaa28805aa8ca4b5a85e4375a799ce85a68458d5a64b4d1
  | 6, 10 => 0x6b6a549e6b58ac7e6af635436af5272e6acc82b86ac987926ab50f936a876f156a56736669f194fb69c9e54d69904ec96984ffb669800097697828dc69658e996951e5e669183bbd68e5b1bd68d0837968d07e9f68906bde68627957684fbf5968353e596821124f67e0848b67d81d7267b860056764fb6a67287a976724e6de67103ec5670c881e670627f366c5192566c490a2665c40e9664a2e4d6637744d6634b817661766a565fdfdb165ed81a465d9faca658d8575657ccbb46575a41664f83f6464f109006452eb0d640c7b0763e85c2b63ccff8763a824536397fc72632c3492631b9b4d62d8cb5d62c7ad3b628562b1627b8a146273fe9861e35eba
  | 6, 11 => 0x76d220ec76cbee9776b13fc476903062768e636576865e3c76790efa766ee6fd766a83c476583ef075be02f57583edf9757dd165757b5f07751d2dd87508f88d74dfc8f774de3fe174c6a80d748bed8274391d8f74289a007404923d7402e2da736c3eab736673f27361579773536d5d730b3a7572eb043272ddee9072dc8f7572d87a3471df203071d35f8e71bd94597141ec5271276558711aed5171106c8c71045df270f1504670380482702a355f701c398570176ec06fd3bb1e6f6d0f5f6f1b4ff26e991aae6e1a826b6e0c2cba6d71deff6d5d4dc16d113c856d0e29456cfaaacb6cf10f6b6c3cd6026c33a3606c1c3b6c6b8fb21f6b8cbb396b7a5d70
  | 6, 12 => 0x82d256fe828431898272603e820da6568202d0eb81f06d128103242c80f522dc80f4170380f4128580e5759f80d42feb80b8c97c80b18522807f8a098076a51f7fefa5537fa4ca357fa1e4517f7a16f57f4c46bf7f01891c7ee26c7b7ede12097ed90fc17e761cb27d58b3167d18f8ad7d14ecb87cfa59d97ccba2397cb3b30f7c8f234f7c1fa32f7bdb22907b98d07a7b8fc70f7b8acdea7b75fa407ae56f737a98c0657a1a3cad7a0b8ded79e743ee79ded465799d347679973c807988b4ed796fc6a87934af8979245e3978e7ad3878ba69f2787346327856ad97784a37a47832c40c7825079177c76e4b77a2850277732a26776a85b47752f080774bfb86
  | 6, 13 => 0x8f6a7ab58f46575b8ee768878ed0210c8e997c848e8b82c38e71201f8d9aff0d8d97b6208d3330428d0ebe468ca1c75b8c764e5c8c5fd6378c4be2508c488a708befb9a88bb1328c8b9167418b63dbf78b49d0598b0df4778b0ab19f8af32bff8ae6b1a68ae435ad8a2fc0b889bc3dae896dabdf8967b2fd894636078912300888ed27e288ce8d0988ba9050889ee77a888fa75187fc077387f329e787e5a18a87a348c387861d43877fcffe877ac84d8747520086f9c17486cfb2ce864f2f86862eae4f8604fe938577d885852f6aa28507f4ca83f3378c83a7f6e483a64b19838cb9c8836543f08339f19c8337ad278335c3de8327622b8302b3d682f7a9aa
  | 6, 14 => 0x990a109798ff858798ba7f0998b61d569874b75a98440b229839f57d98311a659804149497fc608297e859e297e67aaf97d4ee80977cddc19709d55196f0a4fa96c57ec896c0b12c967edfc89635ae23960e384b95c62ad995bdb7e295a2f5c095723097956ad32895495973952e7bf09517e5e994e23c7194e19c7794d4a8c7948a39ea9486a72a944dbabc9437159c940ecf1b93c669ee93bfa212935864a69353153f931eb4e192f9ae4292f6b09392bb609592a2d2b29296efa99274a528924c63dd924ad8ac923054e29228744b91ec9f6e918280509180cfe59129b39190f5ee859099b6c2906843388fc3b0598faa2cc78f95c6748f8b65ae8f764762
  | 6, 15 => 0xa35a4b36a2f4105ba2dee76ea2dc5659a2b6e216a28fc8d4a26b8c33a25c45d6a258df4ea23ca965a2354e0fa21f7fe7a1e53f60a1d908d0a1745b98a10a5eb9a0e18795a0d24733a0b62e74a0731e1ea0208cc69fe1a4aa9fc06a3d9f7a87a89f61e3799edaeba19ed37c699ecf60d39e99574a9e2dbe589dfea99e9dd91c739dccd3d09da9f2ea9d12d40e9cf064099cd3e5c49ca6bdbc9ca61f269ca607d99c9fbad79c9c72169c5909559c224ca49c17af639c029e899bc623109b5bb1f19b5a8a139b52b2589b2df4969b27740c9afeabc89aa6da719a557ea49a31aaa69a23b0e59a158b9b9a0181f199ab1bce9980551b9976ff8e9961f61b990bcb58
  | 6, 16 => 0xac613662ac142108ac139c47abe61769abe11dd4ab79d2ccab6a6e98ab5fb83fab47fe5eab3a3f82ab3644beaaf5111faab8d7fdaa939139aa71fa80aa6baa8baa4ba25eaa0ec6dfa99fc019a974f4a6a8cd2c6da8bcfe7ba8a71a1aa86f1acca86c13e6a8255610a7f04528a7dcea2da7b5d4dca754f5c9a71f544ba6dd93c4a6d71b65a6877131a636e1dca61de4fea5f66f26a5da4240a5c07eeda5bed7a8a564f102a54ca654a5435d03a54349f0a51dfaf1a50738fda50155e6a4d36ceca4c4e036a4ae868da4ac608fa4963bdfa47370f3a46c69efa451de7ea44b4e85a406231da3ecffaaa3e292d5a3a74f86a3a09916a39c6b8ea38e7a68a37ea8d1
  | 6, 17 => 0xb525ac07b5216170b5111350b50a45b7b5088a0ab4f2b450b4d3a14db4be85ccb4659c05b45f1edeb457cd60b442d94eb421d756b4157499b4081b57b3d6fdccb3d1d119b3b8f888b369e4f5b353e1adb34b2de9b3076603b2cefb01b2a00218b2295fe2b224595eb1edf978b1e016edb1d6667ab194ccd3b158ad0fb14c23c6b0e3b6cab0e12fb9b075b182b058ca24b0537284b03b1c5fb0049811aff8c172afedb434afe6968bafdad9ecafd780a7afcba01eaf331a1caf2514f9af06e4c4aefd9f21aeb8e793aeaf7316ae93540bae651889ae61e737ae2c4afeae0bcf42adf62d26adb45f51adb3d45fad119a48ad05f863acd4081bac7da328ac77f2fb
  | 6, 18 => 0xbe942ef4be93f34abe672923be3fe853be14a030be014fb1bdbc8780bd7d1a02bd4a41f6bd0264adbcf80b4bbce41a73bc9d4c23bc8b9d4cbc46e65ebc323848bbf0f846bbf07120bbe7a43ebbe6486fbbca2fcdbbaadf54bb9554cdbb70a784bb2c83cfbb1d3145bb07baebbaf2a1aebad421dfbad3f0c3bad36796bab76194bab6b44eba47a138ba395bbeba2b822dba042ecbb9ea21f2b947be4db9114bf3b8c55b4fb838ffe7b7ec80c0b7ea4c53b7d447e6b7beecdcb7b15b21b7a7f38cb7a54ad1b79bb9cdb777f113b73c8f19b6e903efb68d3f41b68b64efb6270e3bb5dc167cb5d1797eb5c668b8b5ba85f3b5b94823b5a0c1abb540c9c0b533f09f
  | 6, 19 => 0xc7e502ffc7964f45c77e7691c75cace6c74cab47c73fbf3ec72f9761c7230208c71b4c80c701f6d2c6fe3e7cc6fa342cc6e85493c6dbc4ddc6bcc5edc66f7865c64c00a3c631c44cc624a087c61fa59ec608f2bbc5b60d81c58aece5c576664ec52e1fb3c52caadfc50d9204c4dfec6fc4cd4d51c4a8fd0ac492aefdc476406ac46d232dc45ddb95c4575ea3c43bc065c3f570d6c3d46081c38b53ddc3827a75c353aa7fc34759aac3409628c1fd94bec180557dc14d8895c10c1b3bc1009540c0aefa8cc0a94172bfea1328bfccba17bfc6f6c6bfc27170bfa95e87bf8aff87bf899f73bf654938bf3fcb31bf34be3fbf288ef3bf0907cebecb0aa5beaa579f
  | 6, 20 => 0xd0631327d02ede41d012d5cdd000bef7cfd29977cfb2958bcf93d6a0cf812201cf7ec82acf57e870cf290deccf27214dcf0b2d9eced40b9ccec6452ccec2ca99ceb73321ce924676ce8e225cce6a62a9cd7eb7adcd4d4423cd4223a3cd13e5cacd083060cce31d9ccc65a406cc43ba15cc2b733ccc0afce7cc0ab237cbb87a08cb4bff35cb418ca9cadcbb49cad7f953cad5d49ecaccec61ca6a6ab8ca57cec8ca2c216cca2577f5ca17292dca1620dbca148944ca025c78ca011952c9cde932c96eb512c955416bc92eff1fc92a3b87c8fd7c87c8e27018c8d9291ec8d01b93c8c589dfc8bf29d2c8964421c8897092c83a8abdc808bf5dc8021adec7eb7b10
  | 6, 21 => 0xdaba50fada951939da6cceddda5a94e6da29215cda25f71cd96bf2c9d94804e8d902a855d8c5b32fd8ae1a5ad871e3f2d8687675d854e6dad80e38fad8078597d7fe104bd7f17e9ad7e5e446d7806269d72eec8dd6d828a2d6cc8efcd6c8ee69d6a83118d6a61754d6a4d1c7d687bc3ad6683848d66253abd655a816d632e366d51552b6d5081364d4a3bcb0d499d050d43a869fd39ab699d3934a9dd38c70d1d382d5dbd34cb817d2e04dfdd2d79b92d2ca2b1fd2a899a4d29d8d76d290fa21d242f8e3d23889ebd22c5b1ad204e542d1fecb1ad1b228ccd15e3226d1256833d110c9c8d0f8af51d0f3126dd0c9d227d0c2ed06d08e006fd06e3338d0657b73
  | 6, 22 => 0xe5b41e25e59a4bdce58377c9e54f2f0ae5260c39e502a835e4f2e01de4de2998e4ad51dce458c67ce41d75bce3b79e65e3a7505fe3963e6de3507f23e331fad0e2ba5319e221226ae1fa81cde1f99963e1d015a8e1c25e36e1b39f56e1938d46e1921dede17ef874e172e9bce16bbef4e1667ee2e1340614e112bdb2e107e125e0c072b9e0b2b63ee0a276a2e0551cf8e02c6001e00de424df21d78fdf1c1212deb0d72fde62cc22de4bb1a2de49688cde3480bcddd68587ddaadc85dd71a4dadd5bbf0edd580b4fdd3e896add244168dd09d483dc885626dc79afd4dc508e93dc22c7dddbd32fe2dbb7fb9adb7c6105db3264eddb31ed0cdaf7a0c0dad423ee
  | 6, 23 => 0xee2db852ee12c54dee108515ee074f31edff4ae2ed95a377ed557aeded2e695fed0f2146ed03d35fecfead04ece046c1ecc17a98ec9a04c0ec64835cec39337dec3118e7ec2c7454ebf52873ebed4b1aebbb66bdebb11d6beb9e1ad9eb84c763eb650627eb1a9bc8eb116ad0eb0a72d0eb09237fead8cca8ea8af7dbea7e1bbfea289e1be9e508a0e9e3dfc4e9d243d8e9d0ea74e9cf9874e9c4d5cfe9bfc200e9b45d49e9aa99bae991c590e9827d08e918fde8e915f6bce90c08aee8d6a521e8a202a5e892569fe86cf0ede84327bce82f92fee80b65fce7bc1e00e7a21fbae7751ba4e7656a63e738f1a8e72ba74fe703cb5fe68fcee2e5ff1560e5f93c5d
  | 6, 24 => 0xf869e22bf8675f10f85e0625f82deeaef80dc691f7ce2a05f7ae98caf7998eaff760f6a9f75dcfb9f75d89f6f713a9b3f6e37eaff6e1cd84f6af865bf67ab570f667f112f61649e1f58a272bf574dc78f56a71faf569045ef524d273f51666f6f4fbad49f4eb8451f44e454bf43a4527f421cbc3f3b1fbf5f3acd201f3a1f4fef3754450f35752b0f34a8132f3487b4df30425ecf2feec90f2ceea2ff2962ebaf2403a68f224517ef211977ef1dfc445f1deac57f1ca0bb0f1b84c83f19c1696f17ad68ff153f5cff13c95c3f101fc6ef0d41a31f0c61ab8f07b9949f0457ffef00876faefb5a3deef8cb94cef801857ef55cfc6eeb6c0aeeeb4623aee813f2c
  | 6, 25 => 0xffc53f07ffbcfeaeffb3ea6bff2ee50eff0d80a2ff0a572afedcbe71feb1e9e7fe5269ebfdd8b0defdaefc54fda9c5a0fd9737c7fd484f2dfd380cd7fd2ce99afd224669fd1304b1fd03f230fd018889fcfad091fc9291c7fc6071f6fc02cecffbeba59dfbbf59a1fbb45d77fba0a51cfb995e04fb8d1e6afb793a90fb668744fb350750fb30815ffb0ea2f1fafe1eddfaf9a1abfad792e2facfb439fac3d065fa99b34efa5b25cafa56b6befa1d55e6f9f779d9f9eddb67f9e348d9f9b7cd47f995223ff97a93a0f97762a1f9554771f93770f2f92dd199f914bcf6f8ab1084
  | 7, 0 => 0xe532e160dd0f89d0dbed9ef0db6ae630db3a33c0d4c5b2b0d2e3d660d2c2e290d16e72c0cf6d6570cd29d6b0cc838990c9500f20c5bdf350c11c00d0c0c577e0c041eab0bedd9ed0b8bbf6b0b5d6d290b203b970b15b6280af1fed60ae68dfb0a9f6c030a5133e10a4a180909efeca509703723093db680092808eb0907828d08cb2a3508719fb807f0d02407a389060790ca2a076d9aca07695452075d3abb06d33f7406c8af8105c078cc05a02dba0544cdf604e56c6204be9b5d046cf47e0451cc9a0426a5410402104d03e5727603a5f4b30346c6ec0327c54502fbbdeb02c7e1c6020fff7e01dd076b0193adbd01737d880132a60a0122554d011dc737
  | 7, 1 => 0x19c2d8051983ef5b196939d2196926bf19570811194eea6e1917953718ed5c08189246be186b8f5c1867ad1418097fbf17c2485d17c0281517a485a0179ba5681773f9151742223f17416487172371541703b38d16ff67ae16ed244d16c885cc169f5cd9169ad4dc168319a4167ebc1d167506e1161ad833159b56a6155b070715303b8814f312d414755aa7147387c81439cce4141f8fdd140ddc32133606d9131d3b5412d88d1712c7ac7e12b5374512a036a6126ac74e122bc8a911afac1a116093e1111d5c611106cdc71101c9f510af5719109989db108a8de8106602d20f88aeee0f52f7e70f1c517e0edcd7070ed133ec0ecd7e060eb2ba8a0e918799
  | 7, 2 => 0x250036df24c639ab24c4815c24bad1af24ba3ed6249d63ef24923197248349f2244d7067242a74e0241a19e7240356ad23d4986c23bebf2123937e852358f6eb22b3913a225227cd2238b79e2232fccd2209c1492205790021da3c2021b4474221a9023c216845b4214b27412136416c212bd53220bd10b4204508b51fbe639e1f96edc61f505e561f28e87e1ed943511eaec2be1e21c84f1dbf2e791da3c2791da0f8bb1d43fbd41d291e511d22f2e51d0c61251cc1ea541c91f0b51c8d2d2f1c7f660e1c3bd1d81c1a73291c1160c61c02e4e51b96e8611b6588df1b54b30e1b36540e1ad3e37a1a6beff41a52295d1a51558f1a3039c41a28899f19e4b477
  | 7, 3 => 0x327c9e7a3265f7993263f9b831b30d7c315f0dca313507a63116eaad30c2219f30a9414830a6803d307f0a6530797d6f30452eee300d39e9300c253e2ffd69612ff1212a2ff00c9c2f21b87a2f1583e82f1086872dbb214e2d7c3bfb2d2b64b72cfda1512cf45da32ceb381e2cc710002cbbaac62c9d909e2c8995d12c33b3742b7a0cc62b5379482b3beed92b384c952ad2a9b42aa950482a9cb8fe2a339e2929f7564d29e93d1729ac83962990644b293de185292e66d92900b4f728a5bcb4280c081527d93e0027a4a97827928aca27819342276f815f26c74c0626b60929268e2ccc2639e61125e0085925956519257200952563fe192547379b25029ba3
  | 7, 4 => 0x4027bccd400015073fd89f2f3fc0243e3f9ad3953f643da43f521ef63f1911403ef2c9303eb72f933e0da1cd3d9f9c853d9cd9ed3d88f5423d41059b3d32d0403d0bb5b13d084ce73ce83b323ce7d84a3ca49d893c8ae61d3c79d3023c05e1c63bbd9fd83ba453603b9517d93b76d13c3b6b92a33aefec363a9cdd1a3a97ffb83a4a87f93a2919be3a1aa6c239c95bf039559c2f3889bf7238495668382614fb37a8b67b37a1d1e4375c328c36fa74a836c151b1368f6cac3661bf2535e8537e35db239335a83339358f846f35895b043578c84e352b3a5934d1c21a33e83ed833dbc03533c0c90033833edf33740dd13354954533513a6032db8bcc32c96d1e
  | 7, 5 => 0x4c02950f4be20cd84bba97004b8b4c2a4b550f714b43cfa04b36c4a04a93910d4a258bc54a1cb69d49dfd61949d837ae4937a4af48a30f48482cc71147f7376147e5621747c0936847aec13b479295b9477294e64716cec646f3f1d646d9577146ce968746cd9c50465f78f84621c46945d1eda145c57163458b6160455fb1d04541e8484514c0b444efaef644ea489044aae862449d41de4488eff644333198440fed9243fdcee443ee7c4343cc419643cb072843a4cbbe438a0115434d74414307780a42ed440f42de074342a809fe424b4c7341cd32dd41a234a6414c6349412582f0411da5b740fd5c8940f62fdf40b9cff8409f8ab4409e34a4408d4406
  | 7, 6 => 0x562852a0560409b255fdc57d55e7a0d655da718055b00d5b552f3dc75516b86d5514da2a54bb11625400b90d53fc1e2653fb90b353ebb6ee53e3298153d9433553ad13b6538ed0be537f76e6532b31af532569085310cae852e2f8d752d41b9452b23514526f455b52652dd55264f30151bfab7251bbbb7551a2f1b55164663951529dc45111b38450d632f750c1bb7d50a840dd509f8ca3509cfade506e3a1a505960925046c44250429db54fed6a864fc5f4ae4f2308104f1d7d8f4f1c75a54f01e97c4ef5be6c4ed13bb34e31041e4def43ed4dcff4e94d8180284d476b1d4d2f3c8a4d2e4be94d2885244cfebf194cd3f7294c8364a34c6505a34c102132
  | 7, 7 => 0x63d8096f63716914630363cc62125aeb620d6f8d61fe340661b0ce8d619f6a456167758561318505611f665760f5b64260bf4dc960965ffb608a602b604bbc7e603fd01260364b426001d5a75ff63ef25fecffb25faaa4325f938c875f6ce3e65eec2d245ebd6c475e6214035e4f53365e4e7aea5e471a635dfdbd4f5db7a25f5d017f515c6c86d75c5597f65bcd8fcd5b919bb95b8b47325b8a9b545b7badac5b1760205ab5abb15a9a33625a910ab55a5fb9955a4482815a24f22f5a0f56b159bf3e13595bb8d459428c4e58871ddb57c46348572b3dcc56cdce4e56c7b29456a65876567ab1f456713ef9567057c4564fc878564cc3ef563d6c9d563a3637
  | 7, 8 => 0x70821968706ffaba705b213270519bba70227bd66fef2b266f9675c96f653f376f36b6b86f1f7e7a6ebd78496ea16f056e3ca8b56e04382c6d97aec66d7b8cdc6d6ed5cb6d42739e6d16df326ce0bd3b6cd46e566cb455396c96dad26c8cdfa26c33a3606bf88c416bf2d3266bee9c076bd02c766b58cb236b3d020a6afb3f026aeac5db6ad542766a866f276a801d696a75398c6a20792e69da4585699990036986998d6952e2d969415288690b8184690b0d39685bd80f684ad96a67e36ec267af13ba67a3692b679b211f6724e6de6716b47367103ec5664b1a336640f86d6608c413655be55d64f1090064ede01564d6e24c644d15206430b85d63e020e4
  | 7, 9 => 0x7db0481d7d57e2b57d55c27b7c40e7c27b9abeb87b84bff87b7c8fb07b4367897ae964887ac3e1087ac297f57ab727867a7938dc7a5ac6337a076bf279ff8fe979fc07f67985c097795af53878d7caf178ba6f2e77cbd182779b444e776a85b4773a3b4c770282c076e1ad9c76b73a477673e45e7663a7c676518918764401fc76374ac775b7bbb07596bf2d75910ad3759045d87584e2737547f2db74e1c74f749f06a7749a204b745985b3742c1b037414985b740279ad73f742fa73e927a173be14ec73a4843a739f2b397391a15173793d24733d135672f58c2c7278be2072675a3b724ff73c71cfa26f71cce63971801e44712a2db9711403f870f15046
  | 7, 10 => 0x8863d05b881c49d687abe572878389bf877f470c8726336286bb277686ac8c48867440dc8646d6de861b4d85861a5c8185db428985cf5b4385a3bc0f859d96c685823cea857f3777855c72848507f4ca84d2c17584d0ab2d84613cd4841693fa8402ce3784013fe783f3378c83b31a7d83974926838f9fac836cb1a6831991368302b3d682fc96368260f229824f20f6824ebd7681f4635f81d2870381a2fbbd816c4ed881477311813745fe8130b34b8129707a8128f3f38124f5e7811ec7de81127705810644fc80d29a398077f719805efbd8804dee4d801c3ae380067e947fbb0c1d7f82a65d7ed5e67c7e67abc27e2a903d7dcefbd27dc3c7c37db3707d
  | 7, 11 => 0x977c745d96f519d9967edfc8966e67f0964fc4fc95feb81b95f96264959b5dd2958aec45956af0e495546bd09542aab194ffe11f94e23c7194dbd1b494acc952948431fc9477c9879452b81d9437159c94213f9093a06ffc935864a693080b4c92e1305c92bd4609928a0576923c767591ffdd0791869cbe917f8e9791505196913e368f911bcb6190c13cd39094369190761323903af60b8ff96af68f95124e8f8b65ae8f66a91b8f0950aa8ef8c9ee8ed4acb68ea1b5b78e5c135a8e349d828e3118c78d8425078cb80d3c8ca877188c5ba5cf8c53b6888c27a7848b659dc48b1d15ca8ae474e18a713de389941c668969c35588f2ca4188c3fb858899f1fd
  | 7, 12 => 0xa1ea2ffda1a94993a185d949a184c90da156df12a12b7e51a10a5eb9a0e18795a0c6aa12a0bdc985a08ce91fa07a6a93a0643912a05927dda04f7c21a022680c9f57d0349f574e1a9ee8568d9e60f45a9e34edaf9df24a1a9de491ff9ddb52d89dd97e959dc6e8679d717a869cf9c3bc9cee05e09c6b500d9c4dfd449c31e4e49c0a3ca09c08a19f9bed4a379bce994c9bca85189ba44aeb9b87d20b9b4c7f429b2df4969b0132a19a8d182a9a80d3c49a7af97c9a31aaa69a02cdee99d4553f999e3acc9972845b99661cd8991cda3d98e639c898c8770b98a7fe43989ed467988b180e98440b2297e4107297de4ccf97b3be8397a2ad88979476b897941ecf
  | 7, 13 => 0xadcd7c31ada97aa9ad7136f2ad70b361ad48081dac719787ac584a90aba98afbaba7945fab858806ab75d046ab2b8525aaea7c7eaa7319c3a99d0106a96bd003a91c00b9a8fdcabba8f48ae1a8dc75baa8aceb64a888922ba86f1acca86c13e6a837e8f9a77db8c7a7787976a7697e48a7420870a6ea9da8a6bea662a648124ca643b4c5a61c3eeda5ef21d7a5dd0329a5c5513da5c07eeda5938a8ba57263d1a558841ea54e664ba549f6c7a54349f0a5312b42a52b97c7a4c9dd97a4c92733a451de4ea42a80b8a4234630a3dc3944a3d3d878a3bebdf8a3bd12ada38fee89a37ea8d1a32c9765a304b735a2729855a26835d3a258df4ea203df1fa1f4e361
  | 7, 14 => 0xbaa031c9ba7a062eba47a138ba322c81ba11faf3b9fc0058b9a45e1db981579cb96ac126b95ca379b93140c9b8db3bf4b8b93da7b806c79fb800f691b7f96484b7ba7b55b7aa7e56b7794bf6b750509fb6e02c80b6c414e4b6b375dab6498d71b5f481dbb5e0fc76b5c668b8b5bdd37bb5611d4db536f93db51da5ecb5111350b4f2b450b4659c05b41a71fab40748eeb3ef6d88b3c7f7b0b399a266b275c1e6b25ec8e9b1f1f8aeb19f34c8b19e29acb1838f47b158ad0fb14a7c74b141b29ab0bd8805b0b06ff8b0316723b0049811afe37ca7afabcd08af99e6ccaf8e44b8af7aafbbaf1d0a4eaf0a244eaeaf7316ae9fb3e9ae08364cadf62d26adf473f8
  | 7, 15 => 0xc7fd48dcc7b80108c77e7691c77d5d96c74aa3c2c708d5a6c6dc9e7ac68acfd0c66c1ee5c6457565c638f60bc634e73dc613a061c5ca4838c5825014c5742e9cc52d073fc5164b1ec4cca2acc492f2f4c43bc065c3e57ed0c3827a75c3753fb4c33bcbb0c3101f35c242cba7c2157f87c1ad5ec7c18ac36bc169a7a0c1645d2cc1522335c11b76cfc0a94172c09467eac08ae272c088584ac02871dec026c9e4c016ba9bbfeb7902bfd6d0e9bfb0bb14bf942fc8bead66f1be769f18be620e8cbe2c3e52bdf9dc12bdb79b24bd95ab3dbd4e9e51bd4946fdbcc844cbbc41653bbc1d1430bbe6ae2bbb70a784bb67486ebb5f66ffbb553d6fbb32f41dbaf2a1ae
  | 7, 16 => 0xd6494dafd6363344d5f72ec6d58f793dd544585fd519e096d5053b33d4c65289d48d31c6d4034cd6d3f99519d3f12e28d3ba0645d35f5289d2c7c583d2b37aa2d277431ed271ba71d23eabb7d20f18d0d1c37e0ed175aa0ed118e234d0c3bd27d0ab1f49cff609b7cf7791e2cf54f589cee4c42bcedaf033ced40b9cceca0d03ceb7c1d8ce904c00ce63f497ce0e84ffcddc3d11cdc8ba32cd79adfbcccd458fcca5cfb7cbbcb7cecb884e68cb694c08cad8ea57caccec61cacb121ccab0ad57ca965058ca94fea2ca93785dca8c625dca5896e9ca1e5d15c9d81675c98e47ffc9123a57c8f91191c8e27018c8bac5fac88323f1c87c4895c8357a45c82a4e78
  | 7, 17 => 0xe337d007e286305de27df1c3e2760958e2182b15e1edd638e1c02f6ee183f5d5e173acfee07b3ab3e042b81de03fa7b4e010dfbadffd34dddf5c7d15df1c1212df1b03fddeae0fc1de9c7c68de7c5035de53bb01de2570bcde139a83ddf5fcc6ddce86eeddae2572ddaadc85dcf66048dccedae9dc851221dc5b1b28dc06615adbff73e2dbe0235adb7c6105db747efcdb4ac3addb27b5cbdabcacbbda8a437ada70651bda5e734eda1ba67fda067d68da025fd3d9f67adfd9e2caf7d99ad6ebd982c8fbd963f390d916e5cfd7fdd228d7cf11d9d7c3a15ed7c1c93cd7a6873cd7a32b09d753c3f4d749a837d71460e3d7000549d6a4388cd69e5019d676da41
  | 7, 18 => 0xedacebaceda087bded71f1d3ed6973f8ed070007ed03ec8becf3ebfdece046c1eccf062fec9f0221ec85e6b5ec663512ec58a0dbec4ae460ec01c0ebebf3dd49ebeba476ebe13684ebc5bbfbeb8687baeb7d2b56eb6b0ca8eb5f51f7eb5881baeb500845eb1c83beeacf38b1eace13c6eac36ef1eab44034eaac3b0beaa4dc92ea5d0618ea36d74ae9f6ba3be9e3dfc4e9b88a37e9a376e3e9877a69e95ac8b5e9430aa7e8f3ed30e8a9e5dbe892c0b4e7baf5ffe78c552be76e1fb8e7311744e7125d9fe703cb5fe6c3db03e6a45857e6918e0be62388c3e604fcffe5f2c308e5856fa9e5685c65e5563db7e50d18f3e4ee680be45de151e3a3bb46e3412cc1
  | 7, 19 => 0xfe09dc14fdf7bd66fddc089cfdb187fafcd4c3e5fc4e4806fc453af5fbcfa734fba0a51cfb8cf931fb3c38d9fb25dc2ffb23d5c7fb1f7172fabb6945fab21684faa3a2ccfa359d84f9dd0963f9d0f0ddf98cef47f9554771f92dd199f8efc2edf8ec2452f8437cc5f8350b36f8037aa5f7e5a0b6f7a272fef779aaaaf6a010b9f63e7977f5b49804f542c7dcf4ed8e48f4da989ff4b6683ef46969daf4643038f42e45c1f3caa704f3c7c4c5f36e4cfcf303e5cdf303c3f4f2dc4118f2c3d571f29f8f19f29bf981f2894adcf2084b3af1de1c4af1af9c79f13196a3f071128bf05ab396f0457ffef029aa86efb5a3deeee8ad45eeca28f2eeb98278edbd194f
  | 7, 20 => 0xff89d50dff652815ff33d146ff257e59ff0a3806fee73185fee14d72feceb7ccfebb539efe971ab2fe96364ffe87aae0fe5a0e72
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc010100000000c0100
  | 5, 0 => 0x100105000000000000d000000010010500000000c0101000000000000100000000c0100000000000000c00000000c0101000000008510600000000c010300000000c010100000000c01040000000000008000000010010500000400c020300000000c01010000000000000000000010010b00000000c0100000000010010a0000000085109000000000000800000000401030000000085106000000000000700000000c01040000000000006000000010010500000000c010100000000c010400000000401030000000000002
  | 5, 1 => 0xc010100000000c0104000000008510600000000c0100000000000000600000000c010100000000c410600000000c010100000000c01010000000085106000000000000d00000000c010100000000c0100000000000000e00000000c0101000000000000e000000010010a000000010010a00000000c010400000000c0104000000010010a00000000c0104000003004020300000000c010300000000c0104000000010010500000000000020000000000002000000010010b00000000c010100000000c010000000000c0101
  | 5, 2 => 0xc01040000000041106000000010010b00000000c0100000000000000200000000c410600000000c0104000000010010b00000001001050000000100105000000000000d000000000000e00000000c510d000000010010b00000000c01000000000100105000000010010a000000000000600000000c410600000000000060000000000002000000010910d00000400c02030000000000006000000010010500000001001050000000085106000000010010a
  | 6, 0 => 0x60000000000000000000000000d000000000000d00000000000030000000000008000000000000b0000000000009000000000000e000000000000b0000000000005000000010010a000000000000d000000000000d000000000000d0000000085109000000010010a0000000000006000000000000d00000000000040000000000008000000000000d000000000000600000000000030000000000005000000000000600000000000000000000000004000000010010e000000010010500000000000020000000000001
  | 6, 1 => 0x6000000000000b000000000000d000000010010e000000000000b00000000000090000000000005000000010010c00000000000070000000000004000000000000b000000000000300000000c0104000000000000f000000000000400000000000080000000000006000000000000b000000000000c000000010910d0000000000002000000008410c000000010010e0000000000004000000000000c000000000000400000000000090000000000009000000000000b000000000000300000000000060000000000000
  | 6, 2 => 0x1001050000000000005000000010010b000000000000d000000000000600000000000030000000100109000000000000e000000000000d0000000000006000000000000400000000c0103000000000000200000000c010300000000000050000000000008000000000000d000000000000d000000000000e0000000000009000000000000c0000000000009000000000000d000000000000d000000000000b0000000000001000000000000600000000000010000000100104000000000000d00000000401090000000000006
  | 6, 3 => 0x60000000000004000000000000c00000000c0104000000000000300000000000030000000000005000000000000400000000000010000000000003000000000000d00000000c0109000000000000900000000c0104000000000000d0000000000003000000000000d000000010010a000000000000d00000001001030000000000009000000000000e000000000000a00000000c9109000000000000900000000000060000000000003000000000000b000000000000a000000000000c000000000000b0000000000000
  | 6, 4 => 0x3000000010010b000000000000d0000000000006000000010010400000000000050000000000002000000000000b0000000000006000000000000200000000000050000000000002000000000000c000000000000400000000000020000000000004000000000000b00000000c010a0000000100105000000000000a00000001001050000000000004000000000000d00000000c510d000000000000e000000000000c000000000000600000000000070000000109103000000000000d0000000000002000000000000b
  | 6, 5 => 0x10000000100105000000010010e000000010010b000000000000b0000000040108000000000000300000000000090000000000009000000000000d0000000100103000000000000d000000000000b0000000000005000000000000d000000000000900000000000090000000000004000000000000200000000000040000000000001000000000000500000000c01040000000000006000000000000d0000000000002000000000000c000000000000f0000000000005000000000000300000000c0101000000000000c
  | 6, 6 => 0x200000000000060000000000006000000000000a0000000000004000000000000d00000000000060000000000006000000000000c000000000000d000000000000c00000000c010400000000000030000000000004000000010010b000000000000d000000000000600000000000030000000000009000000000000500000000c01010000000000007000000000000d000000010010a000000000000b00000000851090000000000000000000000000d0000000000004000000000000500000000c010a
  | 6, 7 => 0xc000000000000c000000000000b00000000000090000000000007000000000000d000000010010b000000000000b000000000000b000000000000b000000010010e0000000000003000000000000100000000000090000000000009000000000000b0000000000006000000010010e000000000000b0000000000008000000000000d000000010010e0000000000006000000000000d0000000000005000000000000d000000000000a000000000000600000000000060000000000005000000000000d0000000000002
  | 6, 8 => 0x1000000000000d000000000000b0000000000000000000000000d000000000000b0000000000009000000000000d0000000000006000000000000d000000000000100000000c010400000001001090000000000003000000000000d0000000000000000000010010500000000000050000000100105000000000000500000000c010a000000010010c000000000000c000000000000d000000010010b000000010010e000000000000d000000000000d000000010010e000000000000e0000000000004000000008110c
  | 6, 9 => 0x5000000000000c000000000000d000000000000d0000000000006000000000000c00000000000060000000000007000000004010300000000000060000000100109000000000000d00000000000050000000000005000000010010500000000000040000000000001000000000000d000000000000700000000c510d000000010010a00000000000060000000100103000000000000c000000000000c00000000000060000000000004000000010010e0000000000005000000000000400000000000050000000000003
  | 6, 10 => 0x700000000c0104000000000000b00000000c0104000000000000500000000c01030000000000002000000010010e0000000000005000000000000500000000c510d0000000000003000000000000d000000000000e00000000000020000000000006000000000000d0000000000005000000000000b000000000000b000000010010c00000000000050000000000009000000000000d0000000000000000000000000d00000000c01030000000000002000000000000e000000000000d00000000c0104000000000000d
  | 6, 11 => 0xf00000000c0104000000000000d000000000000f000000000000b000000000000c0000000000003000000010010a000000000000d000000000000e000000000000d000000000000500000000c010a000000000000e000000000000b0000000000004000000000000b0000000000007000000000000d000000010010a00000000000060000000000004000000000000600000000000010000000000000000000000000d000000000000600000000000060000000000007000000000000d000000000000c
  | 6, 12 => 0x6000000000000d000000010010b0000000000000000000000000e000000000000f0000000000006000000000000c00000000000060000000000003000000000000d00000000000020000000000005000000010010500000000000030000000000005000000010010e000000000000d000000000000d000000000000d000000000000d00000000000070000000000008000000000000a000000000000a000000000000d0000000000006000000000000400000000000040000000100105000000010010e00000000c0101
  | 6, 13 => 0xd000000000000d00000000000040000000100105000000000000e000000000000600000000000050000000000008000000000000d00000000000020000000000000000000000000d0000000000001000000000000e000000000000d0000000000008000000000000a00000000c01010000000000008000000000000d000000000000a000000000000d000000000000d000000000000c00000000000040000000000001000000000000b000000010010e000000000000d000000000000d00000000c01040000000000000
  | 6, 14 => 0x8510900000000000050000000000004000000010010e000000000000b000000000000d00000000c0104000000000000a0000000000001000000010010e000000000000d0000000000004000000000000000000000000060000000000009000000000000d00000000000050000000000000000000008110c000000004010800000000000050000000000006000000000000c000000000000d000000000000d0000000000007000000000000400000000000010000000000002000000000000d000000000000f000000000000b
  | 6, 15 => 0xd000000000000b000000000000d00000000000040000000000005000000000000b00000000c0104000000000000a000000000000b000000000000d00000000851030000000000006000000000000e000000010010500000000c01030000000000009000000000000500000000c5102000000000000400000000c0101000000000000e0000000000008000000000000a00000000000080000000000005000000010010900000000000050000000000001000000000000d000000010010c000000000000b0000000000001
  | 6, 16 => 0x5000000010010b000000000000a00000000000060000000100105000000000000e000000000000300000000000070000000000005000000000000b000000000000d0000000000006000000000000700000000000030000000100109000000000000f000000000000900000000c010a0000000000001000000000000d000000010010e000000000000d000000000000d000000000000100000000000060000000000009000000000000a000000010010a0000000000002000000010010b00000000000040000000000009
  | 6, 17 => 0x5000000010010e00000000000020000000000005000000000000b000000000000c0000000100105000000000000200000000000090000000000001000000000000100000000c01040000000000009000000000000d00000000000060000000000006000000000000e00000000000060000000000006000000000000c000000000000c0000000000006000000000000b000000000000f000000000000c000000010010e0000000000003000000000000900000000c0109000000000000d000000010010e0000000100103
  | 6, 18 => 0xb000000000000b000000000000c00000000000020000000000002000000000000a00000000000060000000000006000000000000b00000000c01010000000000007000000000000d00000000000060000000000003000000000000d00000000000060000000100105000000000000a00000000000060000000000005000000000000e00000000000040000000000004000000000000b0000000000006000000010010b0000000000004000000010010e000000000000300000000000030000000000007000000000000b
  | 6, 19 => 0x4000000000000d000000000000b0000000000009000000000000c0000000000001000000000000c0000000000008000000000000d0000000000002000000000000500000001001050000000000001000000000000b0000000000009000000000000c000000000000f000000000000d0000000000009000000000000d000000010010e000000000000d000000000000400000000000060000000000005000000000000e000000000000a0000000000004000000000000c00000000c010400000000000060000000000006
  | 6, 20 => 0xd000000000000d00000000000060000000000009000000000000b0000000000004000000000000a00000000c010a00000000c010100000000000040000000040108000000000000600000000000020000000000002000000000000b000000000000d0000000000005000000000000500000000000010000000000008000000000000700000000000020000000000006000000000000b000000000000d000000000000b000000000000e0000000000004000000000000c000000000000d0000000100105000000000000c
  | 6, 21 => 0xc010a00000000000040000000000006000000010010400000000000030000000000008000000000000d0000000000005000000010010b00000000000050000000000004000000000000e0000000000006000000000000d000000000000d000000000000d000000000000500000000000080000000000005000000010010400000000c0100000000000000b000000010910d0000000000003000000010010900000000000080000000100109000000000000b0000000000006000000000000200000000000060000000000005
  | 6, 22 => 0x6000000010010a000000000000100000000c0104000000000000c000000010910d00000000000020000000000004000000000000d000000000000d000000010010300000000000040000000000006000000000000d000000000000f000000000000b00000000000050000000000000000000000000500000000000050000000000006000000000000400000000000060000000000001000000000000c0000000000001000000000000300000000c010a000000000000c000000000000900000000000010000000000006
  | 6, 23 => 0x800000000c0104000000000000d0000000040103000000010010a000000010010b0000000000006000000000000a000000000000b0000000000006000000000000d00000000c410100000000000050000000000005000000010010a0000000000005000000010010e000000008510600000000000050000000040103000000000000e000000000000b000000000000c000000000000900000000000050000000000004000000000000c000000000000600000000000050000000000006000000010010b000000000000b
  | 6, 24 => 0x10000000000006000000000000b000000000000400000001001090000000000003000000000000e000000000000d000000000000f0000000000004000000000000b0000000000000000000010010a0000000000004000000010010b000000000000300000000c010100000000411060000000000006000000000000c000000010010a0000000000006000000010510c00000000000010000000100103000000010010c000000000000d000000000000d000000000000400000000c010900000000000090000000000005
  | 6, 25 => 0xd0000000000005000000000000900000000c010a00000000851060000000000006000000000000100000001001050000000000003000000000000600000000000010000000000006000000000000d000000000000c000000000000e000000000000d00000000000010000000100104000000000000d000000000000600000000c010a000000000000c000000000000d00000000000060000000100105000000010010b000000000000c0000000000009000000000000b000000010010a00000000c01030000000000003
  | 6, 26 => 0xd0000000000004000000000000500000000c0103000000000000500000000c510d0000000000006000000000000d0000000000003000000000000a0000000000003000000010010b000000000000d00000000c4100000000000000d0000000000003000000000000a000000000000c0000000000006000000010010b000000010010400000000c0104000000000000b000000000000b00000000000020000000000004000000000000d00000000000060000000000001000000000000b000000000000a0000000000003
  | 6, 27 => 0xc000000000000500000000c01040000000000006000000000000d00000000c01040000000000006000000008510600000000000000000000000009000000010010e000000000000d0000000000003000000000000100000000c01040000000000005000000000000000000000000060000000000009000000010010a0000000000004000000010010b00000000000040000000000007000000000000d0000000000008000000010010a000000010010e0000000000000000000010010500000000000010000000000007
  | 6, 28 => 0xc0109000000000000c000000000000f0000000000004000000000000d0000000000004000000000000c00000000000040000000000003000000010910d000000000000a000000000000600000000000050000000100103000000000000c000000000000800000000c0109000000000000d000000010910d00000000c010100000000000010000000000008000000000000c000000000000d000000000000900000000c01040000000000001000000000000e0000000000003000000010010500000000000040000000000006
  | 6, 29 => 0x1000000000000d00000000000060000000000002000000000000b000000000000c000000010010a000000000000400000000000060000000000005000000010010b000000000000500000000000060000000000009000000000000b0000000000009000000010010b000000000000d000000000000c0000000000002000000000000600000000000030000000000007000000000000700000000000050000000100105000000010010e0000000000005000000000000b0000000000005000000000000e
  | 6, 30 => 0x9000000000000b00000000c010000000000c010a000000010010500000000000050000000000005000000000000400000000c01030000000000008000000000000b000000000000e00000000851090000000000001000000000000d00000000000020000000000006000000000000600000000000050000000000004000000010010a000000000000d000000000000500000000000030000000000004000000000000d0000000000006000000000000d0000000000006000000000000600000000000050000000000001
  | 6, 31 => 0x100000000000090000000000006000000000000b0000000000003000000010010a000000000000d000000000000c000000010010c0000000000009000000010010e00000000000090000000000004000000010010e000000000000b0000000000005000000000000e00000000000090000000000002000000000000100000000c010900000000c0101000000000000a000000000000b000000000000600000000c0109000000000000d00000000000040000000000009000000000000e000000000000d0000000000002
  | 6, 32 => 0xc4104000000000000d000000000000300000000000070000000000001000000000000d00000000c010a0000000100103000000000000f000000000000d000000000000e000000000000d0000000000006000000000000600000000000010000000000009000000000000a000000000000100000000c0102000000000000d000000000000e000000000000d000000000000900000001001050000000000000000000000000d000000000000e0000000000000000000000000d00000001001030000000000002000000010010b
  | 6, 33 => 0xc000000000000d000000000000d0000000000006000000010010e0000000000001000000010010c00000000000050000000100105000000000000d000000000000e00000000000000000000085106000000000000b00000000c0104000000000000d0000000000003000000010510e000000000000f000000000000b00000000000060000000085106000000000000a000000010010e000000000000500000000000020000000000006000000000000d000000000000600000000c01090000000000005000000010010e
  | 6, 34 => 0xc000000000000b000000000000d00000000851060000000000000000000000000c000000010010c00000000000030000000000006000000000000b000000010510c0000000000008000000000000b000000010010c000000000000b000000000000500000000c0101000000000000b000000000000d000000000000d0000000000009000000000000d000000010010c0000000000005000000000000d000000010010b000000000000d00000000000010000000100109000000010010e000000010010b0000000080108
  | 6, 35 => 0x6000000000000d00000000c010900000000c01040000000100104000000010010500000000000040000000000000000000000000400000000000000000000000006000000000000d0000000000005000000000000a0000000000002000000000000b0000000000001000000000000700000000000040000000000006000000000000e00000000000000000000000000000000000000e000000000000a000000000000b0000000000005000000000000a000000000000c0000000000009000000000000a000000010010a
  | 6, 36 => 0xb000000000000d0000000000006000000000000d0000000000004000000010010e00000000c510d0000000000004000000010010a000000000000d000000000000d000000000000b0000000000006000000000000e0000000000005000000000000d00000000000050000000000009000000010010500000000000050000000000005000000000000500000000000080000000000006000000000000a000000000000d000000000000b0000000000005000000000000d000000000000d0000000000008000000000000f
  | 6, 37 => 0x1000000000000d0000000000000000000010010e000000000000d000000000000d000000000000e000000000000500000000c010100000000000090000000000002000000010010500000000c010300000000000060000000000008000000010910d00000000851060000000000005000000000000a000000000000d000000010010c0000000000004000000000000d0000000100105000000000000d000000000000b000000000000b00000000c01090000000000001000000000000c000000000000b0000000000006
  | 6, 38 => 0x6000000000000c000000000000c000000000000c00000000000040000000000005000000010010a000000000000b00000000000030000000000007000000000000a00000000000070000000000005000000000000d0000000000005000000000000c000000000000d000000000000a00000000000020000000000006000000000000d000000000000a0000000085106000000000000b0000000000001000000000000300000000000060000000000007000000000000b0000000000005000000000000d000000000000e
  | 6, 39 => 0x50000000000009000000010010a000000000000a00000000000030000000000004000000010010e000000000000e0000000100105000000010010c00000000000050000000000009000000000000d000000010010a0000000000000000000000000b0000000000000000000000000d000000000000300000000000050000000085106000000000000d0000000085106000000000000d0000000000009000000000000a000000000000c00000000c510d000000000000d00000000c010000000000000050000000000006
  | 6, 40 => 0x50000000085106000000000000500000000000060000000000006000000010010c00000000000050000000000004000000000000d00000000c9109000000000000c00000000401030000000000006000000010010e0000000000006000000000000d000000000000d000000000000d0000000000007000000000000200000000000060000000100104000000000000c0000000000003000000000000b000000000000d000000000000b000000000000d0000000000002000000000000d00000000c01030000000000009
  | 6, 41 => 0x100104000000000000d000000000000d000000000000d00000000000050000000100105000000000000600000000000050000000100104000000000000b000000000000800000000000040000000000000000000000000b0000000100105000000000000d000000010010e000000000000b000000000000c000000000000d000000010010500000000000050000000000001000000010010e000000000000b000000000000300000000c0109000000000000d00000000c0103000000010010e00000000000050000000000006
  | 6, 42 => 0x200000000c0108000000000000d00000000000060000000000004000000010010c0000000000009000000000000300000000c01040000000100104000000000000b000000000000800000000000040000000000005000000000000e000000000000c0000000000006000000000000600000000c010000000000000010000000000001000000000000c000000000000b000000000000c0000000000001000000000000d000000000000d000000010010300000000c0109000000000000d00000000c0109000000000000d
  | 6, 43 => 0xd000000000000d00000000c010a000000010010e000000000000100000000411060000000000005000000000000500000000c010200000000c0103000000000000d0000000000006000000000000d0000000000003000000000000c0000000000004000000000000d0000000000003000000000000a0000000000002000000000000000000000000070000000000004000000000000a0000000100105000000000000500000000000050000000000000000000000000d000000000000b00000000c01030000000000006
  | 6, 44 => 0xc0103000000000000c0000000000003000000000000d0000000085109000000000000d000000000000d00000000c010a000000000000b0000000000006000000000000d000000000000500000000000050000000000000000000000000b0000000000004000000010010e000000000000a000000000000d000000000000d000000000000b000000010910d000000010010a000000000000b000000010010e000000000000c00000000000060000000000009000000000000d000000000000d000000010010b000000000000d
  | 6, 45 => 0x3000000000000b00000000000060000000000009000000000000c000000000000400000000c010400000000000060000000000006000000000000500000000c010900000000c51020000000000009000000000000d000000010010500000000c01090000000000003000000000000c000000000000b000000000000e00000000000020000000041106000000010010b00000000000060000000000004000000000000f000000000000a000000000000d00000000c01030000000000001000000000000c0000000000009
  | 6, 46 => 0x10010b0000000000001000000000000d000000000000d0000000000001000000000000d00000000000060000000000004000000000000000000000c010a000000010010a000000000000a000000000000d000000000000d000000000000e000000000000d000000000000b0000000100103000000000000d000000000000b000000000000d000000000000a0000000000002000000000000b0000000000006000000010010a000000000000100000000c0103000000000000b000000010010b000000010010b0000000000004
  | 6, 47 => 0x100105000000000000e000000000000d0000000000005000000000000e00000000c0104000000000000400000000000010000000000006000000000000b0000000000003000000000000a00000000000000000000000003000000000000e000000000000d000000000000a0000000000003000000000000b000000000000300000000000070000000000005000000000000c000000000000e0000000000004000000000000d000000000000d000000000000500000000000050000000000007000000000000a0000000000006
  | 6, 48 => 0xe0000000000008000000000000c0000000000006000000000000300000001001050000000000009000000000000f000000010910d000000000000600000000000060000000000001000000000000600000000000030000000000001000000000000b000000000000d000000000000d00000000c01090000000000003000000000000400000000c510d00000000000060000000040109000000000000b0000000000009000000010010a000000000000700000000c0100000000000000d00000000000040000000000006
  | 6, 49 => 0xc0109000000010010a000000000000600000000c01040000000000006000000000000600000001001050000000000001000000000000200000000000060000000000009000000000000d00000000000040000000000005000000000000c000000000000b0000000000003000000000000a0000000100105000000000000b0000000000005000000000000500000000000020000000000000000000000000d000000000000900000000000070000000000006000000000000d000000000000800000000000030000000000005
  | 6, 50 => 0x5000000000000d000000000000b000000000000b00000000000080000000100103000000000000e000000000000b000000000000d00000000c010300000000000040000000000000000000000000500000000000010000000000001000000000000b000000000000a000000000000d0000000000005000000000000c000000000000d000000000000d00000000000060000000000003000000000000600000000c0100000000000000c000000000000c000000000000d000000000000400000000000040000000000001
  | 6, 51 => 0xd0000000000002000000000000b0000000000004000000000000e000000000000b0000000000003000000010010e000000000000900000000000000000000000004000000000000500000000c0101000000000000a000000000000000000000000050000000000002000000000000e000000000000e000000010910d00000000000040000000000005000000000000b000000000000d
  | 7, 0 => 0xd000000000000a0000000000000000000000000d000000000000200000000000090000000000004000000000000e000000000000c0000000000003000000000000d000000000000e000000000000a000000000000b0000000000006000000000000c000000000000a000000000000a0000000000009000000000000000000000000010000000000005000000000000a000000000000d000000000000c0000000000006000000000000e000000000000b000000000000700000000000050000000000005000000000000a
  | 7, 1 => 0xa000000000000d000000000000b000000000000a0000000000007000000000000c000000000000c00000000000040000000000005000000000000a0000000000004000000000000e000000000000a0000000000004000000000000e000000000000b000000000000600000000000040000000000001000000000000d000000000000a000000000000f0000000000007000000000000b0000000000000000000000000d000000000000e0000000000007000000000000a000000000000400000000000090000000000001
  | 7, 2 => 0xc000000000000d0000000000004000000000000b000000000000d00000000000040000000000001000000000000f000000000000c000000000000e0000000000000000000000000c00000000000080000000000002000000000000e0000000000005000000000000600000000000000000000000000000000000000a00000000000060000000000004000000000000d000000000000d0000000000009000000000000500000000000080000000000006000000000000a00000000000020000000000000000000000000c
  | 7, 3 => 0x40000000000004000000000000e000000000000d0000000000005000000000000e0000000000002000000000000f000000000000d000000000000e0000000000004000000000000800000000000030000000000006000000000000b0000000000007000000000000d00000000000060000000000008000000000000d000000000000800000000000030000000000004000000000000c000000000000d0000000000004000000000000e000000000000c000000000000c000000000000b000000000000d0000000000008
  | 7, 4 => 0x400000000000020000000000004000000000000900000000000040000000000009000000000000b00000000000090000000000008000000000000e000000000000e0000000000004000000000000c000000000000c0000000000005000000000000d00000000000000000000000007000000000000c00000000000060000000000008000000000000a000000000000d0000000000006000000000000b000000000000c000000000000400000000000020000000000001000000000000e00000000000030000000000003
  | 7, 5 => 0x3000000000000a000000000000e0000000000009000000000000200000000000040000000000004000000000000a000000000000a000000000000c000000000000a0000000000009000000000000400000000000050000000000007000000000000c000000000000a000000000000c00000000000010000000000004000000000000b000000000000f000000000000b000000000000600000000000010000000000004000000000000a000000000000600000000000090000000000008000000000000d000000000000b
  | 7, 6 => 0xe0000000000008000000000000c000000000000e0000000000004000000000000d000000000000d000000000000d000000000000d0000000000004000000000000a000000000000100000000000030000000000004000000000000e000000000000f0000000000001000000000000a00000000000060000000000002000000000000400000000000030000000000002000000000000e000000000000c0000000000005000000000000a000000000000c000000000000a0000000000005000000000000a0000000000005
  | 7, 7 => 0xa000000000000600000000000070000000000008000000000000000000000000030000000000009000000000000e000000000000a00000000000070000000000001000000000000100000000000040000000000009000000000000d00000000000070000000000000000000000000c000000000000c000000000000f000000000000a0000000000008000000000000a000000000000a000000000000d000000000000c000000000000a000000000000f00000000000050000000000002000000000000e000000000000d
  | 7, 8 => 0xe000000000000c000000000000400000000000090000000000009000000000000e000000000000c00000000000040000000000004000000000000b000000000000b000000000000e000000000000b000000000000500000000000080000000000005000000000000f000000000000d000000000000e000000000000d000000000000b000000000000a000000000000c000000000000c000000000000e0000000000002000000000000e0000000000009000000000000c000000000000c000000000000d0000000000000
  | 7, 9 => 0xa000000000000b0000000000002000000000000b000000000000b000000000000d0000000000002000000000000e000000000000c0000000000004000000000000b0000000000006000000000000d000000000000c00000000000000000000000006000000000000800000000000040000000000004000000000000c000000000000d0000000000004000000000000200000000000050000000000005000000000000a000000000000500000000000090000000000006000000000000e000000000000e0000000000005
  | 7, 10 => 0x7000000000000c000000000000300000000000050000000000001000000000000a00000000000040000000000005000000000000d0000000000001000000000000b000000000000000000000000060000000000001000000000000e000000000000b00000000000040000000000004000000000000c00000000000040000000000006000000000000a000000000000e00000000000000000000000002000000000000000000000000050000000000008000000000000c000000000000e0000000000002000000000000a
  | 7, 11 => 0x1000000000000c00000000000020000000000005000000000000b00000000000040000000000004000000000000c000000000000d0000000000009000000000000a000000000000a000000000000e000000000000f000000000000a00000000000070000000000009000000000000c000000000000a0000000000005000000000000400000000000040000000000003000000000000e000000000000900000000000060000000000008000000000000d00000000000030000000000005000000000000b0000000000000
  | 7, 12 => 0x9000000000000c000000000000500000000000000000000000005000000000000a00000000000040000000000000000000000000b0000000000008000000000000e000000000000c0000000000004000000000000d000000000000b000000000000d000000000000d0000000000007000000000000d0000000000005000000000000e0000000000007000000000000b000000000000b0000000000009000000000000200000000000020000000000005000000000000d00000000000060000000000005000000000000e
  | 7, 13 => 0x40000000000003000000000000c0000000000005000000000000c00000000000080000000000004000000000000a00000000000010000000000003000000000000b0000000000006000000000000e000000000000a00000000000050000000000002000000000000c0000000000009000000000000d0000000000004000000000000e00000000000090000000000005000000000000c000000000000c000000000000500000000000030000000000006000000000000e0000000000009000000000000e000000000000d
  | 7, 14 => 0xe0000000000001000000000000e00000000000050000000000003000000000000a000000000000d0000000000007000000000000a000000000000b000000000000c000000000000d0000000000009000000000000d000000000000b000000000000a0000000000005000000000000b0000000000007000000000000b0000000000006000000000000b0000000000000000000000000e000000000000800000000000080000000000004000000000000500000000000000000000000009000000000000e000000000000e
  | 7, 15 => 0x40000000000004000000000000400000000000090000000000000000000000000b000000000000b000000000000d00000000000090000000000006000000000000000000000000000000000000005000000000000d000000000000e000000000000f000000000000e000000000000d000000000000b00000000000090000000000003000000000000e0000000000004000000000000a0000000000005000000000000c0000000000008000000000000b000000000000b00000000000000000000000006000000000000a
  | 7, 16 => 0x4000000000000c000000000000d0000000000005000000000000e000000000000d00000000000040000000000002000000000000b000000000000a0000000000003000000000000c000000000000a0000000000006000000000000a000000000000a00000000000040000000000006000000000000e0000000000005000000000000f000000000000d000000000000d000000000000e0000000000009000000000000c00000000000050000000000002000000000000d000000000000d000000000000b0000000000006
  | 7, 17 => 0x60000000000000000000000000500000000000050000000000006000000000000c00000000000030000000000005000000000000f000000000000500000000000090000000000006000000000000c000000000000a0000000000000000000000000c000000000000a0000000000001000000000000c000000000000e0000000000001000000000000c0000000000009000000000000a0000000000000000000000000a00000000000060000000000005000000000000a00000000000030000000000001000000000000e
  | 7, 18 => 0xa0000000000002000000000000400000000000030000000000004000000000000c0000000000009000000000000d000000000000900000000000010000000000001000000000000d000000000000d000000000000b0000000000000000000000000e000000000000e000000000000c000000000000c000000000000b0000000000002000000000000b000000000000f000000000000f0000000000003000000000000b000000000000a00000000000010000000000001000000000000c000000000000e000000000000d
  | 7, 19 => 0x1000000000000600000000000040000000000001000000000000c0000000000009000000000000c000000000000600000000000030000000000004000000000000c000000000000c00000000000000000000000003000000000000e000000000000a000000000000c000000000000c000000000000400000000000010000000000003000000000000a00000000000020000000000006000000000000a000000000000a0000000000006000000000000c000000000000f000000000000600000000000000000000000007
  | 7, 20 => 0x90000000000001000000000000b00000000000000000000000008000000000000b00000000000090000000000006000000000000f00000000000050000000000005000000000000a000000000000500000000000020000000000006000000000000b0000000000004000000000000c0000000000005000000000000e000000000000b0000000000004000000000000a000000000000e00000000000080000000000002000000000000c0000000000004000000000000e0000000000009000000000000c000000000000e
  | 7, 21 => 0x3000000000000e0000000000004000000000000c000000000000800000000000030000000000000000000000000e0000000000005000000000000d000000000000a00000000000060000000000000000000000000b000000000000b000000000000c0000000000005000000000000d0000000000003000000000000100000000000030000000000008000000000000b0000000000009000000000000c0000000000001000000000000d00000000000020000000000003000000000000b000000000000a0000000000005
  | 7, 22 => 0xa000000000000b000000000000c000000000000e000000000000a000000000000d000000000000b000000000000200000000000040000000000008000000000000d000000000000b0000000000002000000000000f000000000000700000000000040000000000000000000000000700000000000080000000000006000000000000d00000000000060000000000001000000000000b0000000000008000000000000a0000000000005000000000000e00000000000000000000000002000000000000f000000000000e
  | 7, 23 => 0x2000000000000c000000000000d000000000000a000000000000d000000000000d0000000000006000000000000b000000000000c0000000000006000000000000e000000000000d0000000000005000000000000b000000000000700000000000040000000000005000000000000c000000000000e0000000000003000000000000800000000000040000000000004000000000000e0000000000002000000000000a00000000000060000000000000000000000000b000000000000b000000000000c000000000000e
  | 7, 24 => 0x300000000000080000000000002000000000000c000000000000600000000000060000000000004000000000000600000000000050000000000007000000000000600000000000080000000000000000000000000d0000000000004000000000000d000000000000c000000000000c000000000000e000000000000a000000000000a000000000000a000000000000e000000000000a0000000000000000000000000b0000000000004000000000000a00000000000020000000000000000000000000f0000000000005
  | 7, 25 => 0x3000000000000300000000000060000000000007000000000000d000000000000500000000000070000000000005000000000000e000000000000e0000000000002000000000000b0000000000005000000000000e000000000000a0000000000009000000000000c000000000000a000000000000d000000000000c0000000000004000000000000f0000000000009000000000000c000000000000500000000000040000000000001000000000000e000000000000e0000000000007000000000000e0000000000004
  | 7, 26 => 0xc000000000000200000000000060000000000000000000000000e00000000000060000000000005000000000000d000000000000c00000000000060000000000006000000000000d00000000000050000000000005000000000000f0000000000001000000000000e0000000000009000000000000c000000000000b0000000000001000000000000c0000000000004000000000000a0000000000006000000000000a00000000000000000000000004000000000000800000000000070000000000006000000000000e
  | 7, 27 => 0xe0000000000006000000000000e000000000000c000000000000b000000000000c000000000000500000000000050000000000004000000000000200000000000040000000000006000000000000e000000000000900000000000020000000000000000000000000b000000000000d000000000000200000000000070000000000007000000000000a000000000000000000000000050000000000003000000000000d000000000000e000000000000b0000000000002000000000000b000000000000c000000000000b
  | 7, 28 => 0xb0000000000004000000000000f000000000000e000000000000c00000000000020000000000001000000000000e000000000000a000000000000e000000000000b00000000000030000000000001000000000000a0000000000009000000000000d00000000000090000000000006000000000000b000000000000d0000000000005000000000000a0000000000003000000000000e000000000000500000000000010000000000009000000000000d0000000000004000000000000e000000000000d000000000000c
  | 7, 29 => 0x3000000000000e000000000000d0000000000004000000000000e000000000000f000000000000c000000000000c0000000000004000000000000900000000000020000000000001000000000000a000000000000f000000000000e000000000000c0000000000003000000000000b000000000000e000000000000c0000000000005000000000000a0000000000006000000000000d00000000000040000000000004000000000000d0000000000003000000000000b000000000000b000000000000d0000000000006
  | 7, 30 => 0x400000000000040000000000009000000000000500000000000050000000000005000000000000c000000000000f00000000000000000000000005000000000000d0000000000005000000000000a000000000000d0000000000002000000000000a000000000000800000000000030000000000005000000000000a0000000000009000000000000e000000000000a000000000000c000000000000e0000000000009000000000000600000000000090000000000009000000000000200000000000040000000000006
  | 7, 31 => 0xf0000000000003000000000000d00000000000060000000000001000000000000500000000000010000000000009000000000000c000000000000c000000000000e000000000000a00000000000080000000000003000000000000e000000000000d000000000000100000000000040000000000009000000000000c000000000000b0000000000009000000000000b0000000000007000000000000e0000000000005000000000000a0000000000006000000000000c0000000000001000000000000d0000000000003
  | 7, 32 => 0xc000000000000200000000000040000000000009000000000000e000000000000b000000000000a00000000000020000000000004000000000000a00000000000010000000000000000000000000a0000000000007000000000000a0000000000006000000000000e0000000000005000000000000e000000000000c00000000000020000000000006000000000000e0000000000008000000000000e000000000000a00000000000010000000000004000000000000600000000000050000000000003000000000000a
  | 7, 33 => 0xe0000000000002000000000000c000000000000f000000000000a00000000000030000000000004000000000000a0000000000004000000000000d0000000000002000000000000c000000000000d000000000000f000000000000e00000000000050000000000002000000000000e000000000000c0000000000004000000000000a0000000000008000000000000c00000000000050000000000008000000000000c000000000000e000000000000f000000000000a0000000000004000000000000b0000000000002
  | 7, 34 => 0x6000000000000e0000000000009000000000000f0000000000005000000000000c000000000000e0000000000003000000000000000000000000050000000000009000000000000600000000000060000000000003000000000000c00000000000080000000000009000000000000e00000000000050000000000009000000000000e00000000000030000000000000000000000000c000000000000e0000000000006000000000000c000000000000b0000000000003000000000000b00000000000070000000000001
  | 7, 35 => 0x5000000000000c0000000000007000000000000400000000000020000000000003000000000000c000000000000e000000000000e0000000000009000000000000d000000000000c000000000000c0000000000009000000000000a0000000000000000000000000400000000000080000000000009000000000000b000000000000c000000000000f000000000000b000000000000700000000000010000000000006000000000000000000000000040000000000009000000000000a00000000000090000000000009
  | 7, 36 => 0xd000000000000d0000000000002000000000000d000000000000a0000000000004000000000000f000000000000e000000000000a000000000000e000000000000f0000000000000000000000000e0000000000007000000000000a00000000000050000000000000000000000000b00000000000020000000000006000000000000c0000000000004000000000000a000000000000e000000000000e000000000000d000000000000e000000000000a000000000000d000000000000300000000000060000000000005
  | 7, 37 => 0x800000000000040000000000000000000000000c000000000000c00000000000060000000000003000000000000a00000000000020000000000001000000000000400000000000060000000000003000000000000c0000000000009000000000000a000000000000a000000000000c0000000000009000000000000a000000000000d0000000000000000000000000e000000000000e000000000000600000000000020000000000004000000000000c000000000000e000000000000a000000000000b000000000000b
  | 7, 38 => 0xd000000000000e000000000000a000000000000f00000000000060000000000001000000000000a000000000000d000000000000400000000000040000000000007000000000000e00000000000080000000000009000000000000300000000000030000000000006000000000000b0000000000009000000000000e000000000000200000000000060000000000003000000000000500000000000050000000000006000000000000d000000000000900000000000050000000000009000000000000c000000000000b
  | 7, 39 => 0xd000000000000500000000000010000000000003000000000000900000000000010000000000006000000000000a000000000000b0000000000007000000000000a000000000000b00000000000090000000000007000000000000c00000000000000000000000003000000000000400000000000090000000000005000000000000c000000000000b0000000000004000000000000a000000000000d000000000000c000000000000d0000000000000000000000000500000000000020000000000001000000000000e
  | 7, 40 => 0x20000000000008000000000000b000000000000d000000000000c00000000000090000000000003000000000000c00000000000080000000000005000000000000a000000000000b0000000000005
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_197 roots_197 5 s ws hint
  | 1 => checkCutEntry dom_209 roots_209 5 s ws hint
  | 2 => checkCutEntry dom_195 roots_195 5 s ws hint
  | 3 => checkCutEntry dom_224 roots_224 6 s ws hint
  | 4 => checkCutEntry dom_225 roots_225 6 s ws hint
  | 5 => checkCutEntry dom_230 roots_230 6 s ws hint
  | 6 => checkCutEntry dom_173 roots_173 5 s ws hint
  | 7 => checkCutEntry dom_217 roots_217 5 s ws hint
  | 8 => checkCutEntry dom_180 roots_180 5 s ws hint
  | 9 => checkCutEntry dom_226 roots_226 6 s ws hint
  | 10 => checkCutEntry dom_227 roots_227 6 s ws hint
  | 11 => checkCutEntry dom_228 roots_228 6 s ws hint
  | 12 => checkCutEntry dom_229 roots_229 6 s ws hint
  | 13 => checkCutEntry dom_221 roots_221 6 s ws hint
  | 14 => checkCutEntry dom_231 roots_231 6 s ws hint
  | 15 => checkCutEntry dom_215 roots_215 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_232 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_197 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_209 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_195 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_224 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_225 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_230 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_173 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_217 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_180 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_226 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_227 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_228 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_229 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_221 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_231 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_215 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_232 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_232 == dom_232) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_232 goalM u ys) : RunD dom_232 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_232 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
private theorem z_3 : ∀ i, 0 ≤ i → i < 0 → (Z 3) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 3 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 3 → (Z 4) i = true := z_4_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 16 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_16 : ∀ i, 16 ≤ i → i < 19 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 19 → (Z 5) i = true := (range_split z_5_0 z_5_16)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_0 : ∀ i, 0 ≤ i → i < 16 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_16 : ∀ i, 16 ≤ i → i < 32 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_32 : ∀ i, 32 ≤ i → i < 48 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_48 : ∀ i, 48 ≤ i → i < 64 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_64 : ∀ i, 64 ≤ i → i < 80 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_80 : ∀ i, 80 ≤ i → i < 96 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_96 : ∀ i, 96 ≤ i → i < 112 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_112 : ∀ i, 112 ≤ i → i < 128 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_128 : ∀ i, 128 ≤ i → i < 144 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_144 : ∀ i, 144 ≤ i → i < 160 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_160 : ∀ i, 160 ≤ i → i < 176 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_176 : ∀ i, 176 ≤ i → i < 192 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_192 : ∀ i, 192 ≤ i → i < 208 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_208 : ∀ i, 208 ≤ i → i < 224 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_224 : ∀ i, 224 ≤ i → i < 240 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_240 : ∀ i, 240 ≤ i → i < 256 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_256 : ∀ i, 256 ≤ i → i < 272 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_272 : ∀ i, 272 ≤ i → i < 288 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_288 : ∀ i, 288 ≤ i → i < 304 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_304 : ∀ i, 304 ≤ i → i < 320 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_320 : ∀ i, 320 ≤ i → i < 336 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_336 : ∀ i, 336 ≤ i → i < 352 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_352 : ∀ i, 352 ≤ i → i < 368 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_368 : ∀ i, 368 ≤ i → i < 384 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_384 : ∀ i, 384 ≤ i → i < 392 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 8 384 = true)
private theorem z_6 : ∀ i, 0 ≤ i → i < 392 → (Z 6) i = true := (range_split (range_split (range_split (range_split z_6_0 (range_split z_6_16 z_6_32)) (range_split z_6_48 (range_split z_6_64 z_6_80))) (range_split (range_split z_6_96 (range_split z_6_112 z_6_128)) (range_split z_6_144 (range_split z_6_160 z_6_176)))) (range_split (range_split (range_split z_6_192 (range_split z_6_208 z_6_224)) (range_split z_6_240 (range_split z_6_256 z_6_272))) (range_split (range_split z_6_288 (range_split z_6_304 z_6_320)) (range_split (range_split z_6_336 z_6_352) (range_split z_6_368 z_6_384)))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_0 : ∀ i, 0 ≤ i → i < 16 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_16 : ∀ i, 16 ≤ i → i < 32 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_32 : ∀ i, 32 ≤ i → i < 48 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_48 : ∀ i, 48 ≤ i → i < 64 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_64 : ∀ i, 64 ≤ i → i < 80 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_80 : ∀ i, 80 ≤ i → i < 96 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_96 : ∀ i, 96 ≤ i → i < 112 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_112 : ∀ i, 112 ≤ i → i < 128 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_128 : ∀ i, 128 ≤ i → i < 144 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_144 : ∀ i, 144 ≤ i → i < 160 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_160 : ∀ i, 160 ≤ i → i < 176 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_176 : ∀ i, 176 ≤ i → i < 192 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_192 : ∀ i, 192 ≤ i → i < 208 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_208 : ∀ i, 208 ≤ i → i < 224 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_224 : ∀ i, 224 ≤ i → i < 240 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_240 : ∀ i, 240 ≤ i → i < 256 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_256 : ∀ i, 256 ≤ i → i < 272 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_272 : ∀ i, 272 ≤ i → i < 288 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_288 : ∀ i, 288 ≤ i → i < 304 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_304 : ∀ i, 304 ≤ i → i < 320 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_320 : ∀ i, 320 ≤ i → i < 336 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_336 : ∀ i, 336 ≤ i → i < 352 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_352 : ∀ i, 352 ≤ i → i < 368 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_368 : ∀ i, 368 ≤ i → i < 384 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_384 : ∀ i, 384 ≤ i → i < 397 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 13 384 = true)
private theorem z_7 : ∀ i, 0 ≤ i → i < 397 → (Z 7) i = true := (range_split (range_split (range_split (range_split z_7_0 (range_split z_7_16 z_7_32)) (range_split z_7_48 (range_split z_7_64 z_7_80))) (range_split (range_split z_7_96 (range_split z_7_112 z_7_128)) (range_split z_7_144 (range_split z_7_160 z_7_176)))) (range_split (range_split (range_split z_7_192 (range_split z_7_208 z_7_224)) (range_split z_7_240 (range_split z_7_256 z_7_272))) (range_split (range_split z_7_288 (range_split z_7_304 z_7_320)) (range_split (range_split z_7_336 z_7_352) (range_split z_7_368 z_7_384)))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_8_0 : ∀ i, 0 ≤ i → i < 16 → (Z 8) i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_8_16 : ∀ i, 16 ≤ i → i < 32 → (Z 8) i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_8_32 : ∀ i, 32 ≤ i → i < 45 → (Z 8) i = true := span_ok (by decide +kernel : span (Z 8) 13 32 = true)
private theorem z_8 : ∀ i, 0 ≤ i → i < 45 → (Z 8) i = true := (range_split z_8_0 (range_split z_8_16 z_8_32))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_9_0 : ∀ i, 0 ≤ i → i < 1 → (Z 9) i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
private theorem z_9 : ∀ i, 0 ≤ i → i < 1 → (Z 9) i = true := z_9_0
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
  · exact fun i hi => z_4 i (Nat.zero_le i) hi
  · exact fun i hi => z_5 i (Nat.zero_le i) hi
  · exact fun i hi => z_6 i (Nat.zero_le i) hi
  · exact fun i hi => z_7 i (Nat.zero_le i) hi
  · exact fun i hi => z_8 i (Nat.zero_le i) hi
  · exact fun i hi => z_9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_232 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_232 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_232 roots_232 goal_232 10 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_232 goal_232 := by
    have h0 : isConstB dom_232 goal_232 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'; have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_232
theorem low_232 : Lower dom_232 roots_232 goal_232 10 := S_232.noCircuit
def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_top_bits : ∀ r : Fin 64, roots_232.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_top_lt : ∀ r : Fin 64, dom_232.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_232 T)
    (hlow : Lower dom_232 roots_232 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_232, Avail mask256 roots_232 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_232 hfan 0 roots_232 roots_232 rfl hsup0
  set out := (execN C.gates roots_232).getD C.output 0
  have hout : out &&& dom_232 = T &&& dom_232 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_top_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_232 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_top_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_232).map (·.testBit r)).getD C.output false = out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_232)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2; exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_232.testBit r = false := by
        apply Nat.testBit_lt_two_pow; have hR : dom_232 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le hR (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_232).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hdtop : dom_232 &&& mask256 = dom_232 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_232 = T &&& dom_232 := by rw [Nat.and_assoc, Nat.and_comm mask256 dom_232, hdtop, hout]
  have hnc_m : ¬ IsConst dom_232 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hdtop]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws_top : ∀ w ∈ ws, Avail dom_232 roots_232 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_232, hdtop]⟩
  obtain ⟨q, next, hq, hav_q, _⟩ := contraction hdtop hdtop hnc_m hrun (show NatReach dom_232 roots_232 0 roots_232 from rfl) hws_top
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t; have : C.gates.length ≤ t := hsz; omega
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩], 15⟩
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909583563102937088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
theorem hT_top : ∀ r : Fin 64, goal_232.testBit r.val = (16909583563102937088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909583563102937088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (16909583563102937088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_232 10 hT_top (by unfold IsConst; decide) low_232
end PEqualNP.Outside.V_meta_77976__k10_aux
theorem PEqualNP.Outside.V_meta_77976__k10 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909583563102937088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
   ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909583563102937088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_77976__k10_aux.upper, PEqualNP.Outside.V_meta_77976__k10_aux.lower⟩
