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

namespace PEqualNP.Outside.V_meta_77646__k10_aux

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
def dom_113 : Nat := 0xcc00cc
def goal_113 : Nat := 0xc80080
def roots_113 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]
def dom_145 : Nat := 0xf0f0
def goal_145 : Nat := 0xe080
def roots_145 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]
def dom_149 : Nat := 0xf0f000000000
def goal_149 : Nat := 0xe08000000000
def roots_149 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]
def dom_157 : Nat := 0xff0000000000
def goal_157 : Nat := 0xe80000000000
def roots_157 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
def dom_165 : Nat := 0xa0a0a0a0a0a0a0a
def goal_165 : Nat := 0xa0808080a080000
def roots_165 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_177 : Nat := 0xcc00cc00cc00cc
def goal_177 : Nat := 0xc8008800c80080
def roots_177 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_185 : Nat := 0xaaaa0000aaaa
def goal_185 : Nat := 0xa8880000a080
def roots_185 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_189 : Nat := 0xcccc0000cccc
def goal_189 : Nat := 0xc8880000c080
def roots_189 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_193 : Nat := 0xf0f00000f0f0
def goal_193 : Nat := 0xe0800000e080
def roots_193 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_197 : Nat := 0xff000000ff00
def goal_197 : Nat := 0xe8000000e000
def roots_197 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
def dom_205 : Nat := 0xcccccccc
def goal_205 : Nat := 0xc8c8c080
def roots_205 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_209 : Nat := 0xf0f0f0f0
def goal_209 : Nat := 0xe0c0e080
def roots_209 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_211 : Nat := 0xf0f0f0f000000000
def goal_211 : Nat := 0xe0c0e08000000000
def roots_211 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_212 : Nat := 0xff00ff
def goal_212 : Nat := 0xc80080
def roots_212 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
def dom_213 : Nat := 0xff00ff00
def goal_213 : Nat := 0xea00e000
def roots_213 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
def dom_215 : Nat := 0xff00ff0000000000
def goal_215 : Nat := 0xea00e80000000000
def roots_215 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
def dom_216 : Nat := 0xffff
def goal_216 : Nat := 0xe080
def roots_216 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_217 : Nat := 0xffff0000
def goal_217 : Nat := 0xeac80000
def roots_217 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_218 : Nat := 0xffff00000000
def goal_218 : Nat := 0xe88800000000
def roots_218 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_221 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_221 : Nat := 0xaa88a888aa88a080
def roots_221 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_223 : Nat := 0xcccccccccccccccc
def goal_223 : Nat := 0xc8c8c888c8c8c080
def roots_223 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_224 : Nat := 0xf0f0f0f0f0f0f0f
def goal_224 : Nat := 0xa0808080a080000
def roots_224 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_225 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_225 : Nat := 0xe0c0e080e0c0e080
def roots_225 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_226 : Nat := 0xff00ff00ff00ff
def goal_226 : Nat := 0xc8008800c80080
def roots_226 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_227 : Nat := 0xff00ff00ff00ff00
def goal_227 : Nat := 0xea00e800ea00e000
def roots_227 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_228 : Nat := 0xffff0000ffff
def goal_228 : Nat := 0xe8880000e080
def roots_228 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_230 : Nat := 0xffffffff
def goal_230 : Nat := 0xeac8e080
def roots_230 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_231 : Nat := 0xffffffff00000000
def goal_231 : Nat := 0xeac8e88800000000
def roots_231 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_232 : Nat := 0xffffffffffffffff
def goal_232 : Nat := 0xeac8e888eac8e080
def roots_232 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_113
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (6, 7), (6, 22), (18, 19), (18, 22)]
def r1sG : List Nat := [3, 3, 6, 6, 18, 18]
def r2sG : List Nat := [7, 19, 7, 22, 19, 22]
def mpG : Nat := 0x3f
def pool6G : List Nat := [6610258105095, 19804196308755, 3375945422355, 19817029899030, 6674429973270, 6610005460743, 3324356265735, 6622941677319, 6610258102023, 3324608120583, 3311470580487, 3324355482375, 6610257122055, 6610257908487, 19804397638407, 3376147731207, 3324607141383, 3311723025927, 19804397442567, 6623142811143]
def xsM : List Nat := roots_113.map (· &&& dom_113)
def goalM : Nat := goal_113 &&& dom_113
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x60d97ac0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00000000000000c000c00000000000880088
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_113 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_113 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)], [(0xaaaa0000aaaa, 15)], [(0xf0f00000f0f0, 12)], [(0xa0a0a0a0a0a0a0a, 3), (0xaaaa0000aaaa, 15)], [(0xa0a0a0a0a0a0a0a, 3), (0xf0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_113 == dom_113) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_113 goalM u ys) : RunD dom_113 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_113 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_113 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_113 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_113 roots_113 goal_113 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_113 goal_113 := by
    have h0 : isConstB dom_113 goal_113 = false := by decide +kernel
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
end S_113
theorem low_113 : Lower dom_113 roots_113 goal_113 4 := S_113.noCircuit
namespace S_145
def pairsG : List (Nat × Nat) := [(5, 7), (5, 13), (6, 7), (6, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [5, 5, 6, 6, 12, 12]
def r2sG : List Nat := [7, 13, 7, 14, 13, 14]
def mpG : Nat := 0x3f
def pool6G : List Nat := [6618746850567, 13215715952397, 5549198872077, 13219993685262, 6648693722382, 6618628949767, 5523412682503, 6622941153031, 6618746849031, 5523530188551, 5519117323527, 5523412290823, 6618746391815, 6618746785031, 13215816617223, 5549299993863, 5523529731591, 5519235157511, 13215816551943, 6623041752583]
def xsM : List Nat := roots_145.map (· &&& dom_145)
def goalM : Nat := goal_145 &&& dom_145
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa7885240
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000c0c0000000000000a0a0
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_145 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_145 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)], [(0xaa00aa00aa00aa, 7)], [(0xcc00cc00cc00cc, 6)], [(0x2222222222222222, 1), (0xaa00aa00aa00aa, 7)], [(0x2222222222222222, 1), (0xcc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_145 == dom_145) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_145 goalM u ys) : RunD dom_145 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_145 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_145 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_145 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_145 roots_145 goal_145 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_145 goal_145 := by
    have h0 : isConstB dom_145 goal_145 = false := by decide +kernel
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
end S_145
theorem low_145 : Lower dom_145 roots_145 goal_145 4 := S_145.noCircuit
namespace S_149
def pairsG : List (Nat × Nat) := [(37, 39), (37, 45), (38, 39), (38, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [37, 37, 38, 38, 44, 44]
def r2sG : List Nat := [39, 45, 39, 46, 45, 46]
def mpG : Nat := 0x3f
def pool6G : List Nat := [41941096869159, 48538065970989, 40871548890669, 48542343703854, 41971043740974, 41940978968359, 40845762701095, 41945291171623, 41941096867623, 40845880207143, 40841467342119, 40845762309415, 41941096410407, 41941096803623, 48538166635815, 40871650012455, 40845879750183, 40841585176103, 48538166570535, 41945391771175]
def xsM : List Nat := roots_149.map (· &&& dom_149)
def goalM : Nat := goal_149 &&& dom_149
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x501ff582
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000c0c0000000000000a0a000000000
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_149 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_149 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)], [(0xaa00aa00aa00aa, 7)], [(0xcc00cc00cc00cc, 6)], [(0x2222222222222222, 1), (0xaa00aa00aa00aa, 7)], [(0x2222222222222222, 1), (0xcc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_149 == dom_149) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_149 goalM u ys) : RunD dom_149 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_149 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_149 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_149 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_149 roots_149 goal_149 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_149 goal_149 := by
    have h0 : isConstB dom_149 goal_149 = false := by decide +kernel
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
end S_149
theorem low_149 : Lower dom_149 roots_149 goal_149 4 := S_149.noCircuit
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
namespace S_165
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (9, 25), (11, 27), (11, 43), (17, 19), (17, 25), (33, 35), (41, 43), (41, 57), (49, 51), (49, 57)]
def r1sG : List Nat := [3, 3, 9, 11, 11, 17, 17, 33, 41, 41, 49, 49]
def r2sG : List Nat := [19, 35, 25, 27, 43, 19, 25, 35, 43, 57, 51, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := [3371835790099, 53923500725011, 53889780095251, 53889645355795, 18705273269011, 12271413177107, 54087346500371, 53889778397971, 54052986755353, 54052215003929, 45118817643289, 45290616335129, 54087348990745, 53923367031587, 3475453974819, 45291253478179, 36495160457507, 3475318716707, 45127910894379, 3509679893299]
def xsM : List Nat := roots_165.map (· &&& dom_165)
def goalM : Nat := goal_165 &&& dom_165
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2b02ffc9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000a0a00000a0a00000a000a000a000a000808080808080808
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf800000000000000c60000000000000031c000000000000001b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf920000000000000e6d0000000000000b5c00000000000005bb
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 4 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 4 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 4 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_165 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_165 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_165 == dom_165) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_165 goalM u ys) : RunD dom_165 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_165 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_165 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_165 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_165 roots_165 goal_165 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_165 goal_165 := by
    have h0 : isConstB dom_165 goal_165 = false := by decide +kernel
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
end S_165
theorem low_165 : Lower dom_165 roots_165 goal_165 4 := S_165.noCircuit
theorem low_177 : Lower dom_177 roots_177 goal_177 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_113
namespace S_185
def pairsG : List (Nat × Nat) := [(3, 7), (3, 35), (5, 7), (5, 13), (9, 13), (11, 15), (11, 43), (33, 35), (37, 39), (37, 45), (41, 43), (41, 45)]
def r1sG : List Nat := [3, 3, 5, 5, 9, 11, 11, 33, 37, 37, 41, 41]
def r2sG : List Nat := [7, 35, 7, 13, 13, 15, 43, 35, 39, 45, 43, 45]
def mpG : Nat := 0xfff
def pool6G : List Nat := [3345964533511, 45093552327943, 40729796092679, 5657162752775, 3458004625159, 45093550369543, 9917266332941, 45238941323021, 45256761223949, 3458139360547, 3458071735587, 3475252258603, 45127912074539, 45238941321005, 45239076064557, 12253594324269, 45238941330221, 40858208896775, 36305979770631, 10055208601351]
def xsM : List Nat := roots_185.map (· &&& dom_185)
def goalM : Nat := goal_185 &&& dom_185
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf9dfd4ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000000000000aa000000aa000000a0a00000a0a00000888800008888
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf800000000000000c70000000000000030c0000000000000063
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc20000000000000e780000000000000b3d00000000000005e7
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 4 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 4 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 4 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_185 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_185 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_185 == dom_185) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_185 goalM u ys) : RunD dom_185 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_185 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_185 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_185 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_185 roots_185 goal_185 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_185 goal_185 := by
    have h0 : isConstB dom_185 goal_185 = false := by decide +kernel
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
end S_185
theorem low_185 : Lower dom_185 roots_185 goal_185 4 := S_185.noCircuit
namespace S_189
def pairsG : List (Nat × Nat) := [(3, 7), (3, 35), (6, 7), (6, 14), (10, 14), (11, 15), (11, 43), (34, 35), (38, 39), (38, 46), (42, 43), (42, 46)]
def r1sG : List Nat := [3, 3, 6, 6, 10, 11, 11, 34, 38, 38, 42, 42]
def r2sG : List Nat := [7, 35, 7, 14, 14, 15, 43, 35, 39, 46, 43, 46]
def mpG : Nat := 0xfff
def pool6G : List Nat := [3345964533511, 46193080733191, 41829324497671, 6760986190599, 3462316369671, 46193078840071, 11021072928270, 46342747918094, 46360584661774, 3462451105315, 3462383480355, 3479564068651, 46227440479787, 46342747916078, 46342882659886, 12257889291822, 46342747925294, 41962015491847, 37409803142919, 11159031973639]
def xsM : List Nat := roots_189.map (· &&& dom_189)
def goalM : Nat := goal_189 &&& dom_189
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3ea02f56
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000000000000cc000000cc000000c0c00000c0c00000888800008888
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf800000000000000c70000000000000030c0000000000000063
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc20000000000000e780000000000000b3d00000000000005e7
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 4 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 4 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 4 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_189 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_189 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_189 == dom_189) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_189 goalM u ys) : RunD dom_189 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_189 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_189 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_189 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_189 roots_189 goal_189 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_189 goal_189 := by
    have h0 : isConstB dom_189 goal_189 = false := by decide +kernel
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
end S_189
theorem low_189 : Lower dom_189 roots_189 goal_189 4 := S_189.noCircuit
theorem low_193 : Lower dom_193 roots_193 goal_193 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_145
theorem low_197 : Lower dom_197 roots_197 goal_197 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000000000, 11, 43)] (by decide +kernel) (by decide +kernel) low_157
theorem low_205 : Lower dom_205 roots_205 goal_205 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00, 6, 14)] (by decide +kernel) (by decide +kernel) low_113
theorem low_209 : Lower dom_209 roots_209 goal_209 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000, 6, 22)] (by decide +kernel) (by decide +kernel) low_145
theorem low_211 : Lower dom_211 roots_211 goal_211 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000000000000, 38, 54)] (by decide +kernel) (by decide +kernel) low_149
theorem low_212 : Lower dom_212 roots_212 goal_212 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc, 5, 7)] (by decide +kernel) (by decide +kernel) low_113
namespace S_213
def pairsG : List (Nat × Nat) := [(9, 13), (9, 25), (10, 14), (11, 15), (11, 27), (12, 13), (12, 14), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [9, 9, 10, 11, 11, 12, 12, 24, 26, 26, 28, 28]
def r2sG : List Nat := [13, 25, 14, 15, 27, 13, 14, 25, 27, 30, 29, 30]
def mpG : Nat := 0xfff
def pool6G : List Nat := [9947346439437, 30833755753741, 30825451949581, 30825418266893, 13233232222989, 12206735235853, 30907055283469, 30825450970381, 30898465345038, 30898146578190, 28630437468942, 28707746880270, 30907056397582, 30833722854681, 10007745465881, 28708032027929, 26509008772633, 10007711653401, 28634984094491, 10016301914909]
def xsM : List Nat := roots_213.map (· &&& dom_213)
def goalM : Nat := goal_213 &&& dom_213
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8299b27f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000f000f00000000000cc00cc0000000000aa00aa00
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf800000000000000c60000000000000031c000000000000001b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf920000000000000e6d0000000000000b5c00000000000005bb
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 4 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 4 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 4 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_213 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_213 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_213 == dom_213) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_213 goalM u ys) : RunD dom_213 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_213 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_213 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_213 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_213 roots_213 goal_213 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_213 goal_213 := by
    have h0 : isConstB dom_213 goal_213 = false := by decide +kernel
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
end S_213
theorem low_213 : Lower dom_213 roots_213 goal_213 4 := S_213.noCircuit
theorem low_215 : Lower dom_215 roots_215 goal_215 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000000000, 41, 57)] (by decide +kernel) (by decide +kernel) low_157
theorem low_216 : Lower dom_216 roots_216 goal_216 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0, 3, 7)] (by decide +kernel) (by decide +kernel) low_145
namespace S_217
def pairsG : List (Nat × Nat) := [(17, 19), (17, 25), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [17, 17, 18, 18, 20, 21, 21, 24, 26, 26, 28, 28]
def r2sG : List Nat := [19, 25, 19, 22, 22, 23, 29, 25, 27, 30, 29, 30]
def mpG : Nat := 0xfff
def pool6G : List Nat := [18782245557011, 30859811690003, 28677934094611, 19903350184211, 18803771120403, 30859811233043, 22067895932438, 30898281191190, 30907056397590, 18803838490137, 18803804675609, 18812394937117, 30876991561245, 30898281190174, 30898348561950, 23201700189726, 30898281192734, 28707914978067, 26466025935635, 22102373110547]
def xsM : List Nat := roots_217.map (· &&& dom_217)
def goalM : Nat := goal_217 &&& dom_217
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe9e6f74a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000f0f0000000000000cccc000000000000aaaa0000
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf800000000000000c70000000000000030c0000000000000063
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc20000000000000e780000000000000b3d00000000000005e7
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 4 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 4 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 4 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_217 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_217 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_217 == dom_217) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_217 goalM u ys) : RunD dom_217 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_217 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_217 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_217 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_217 roots_217 goal_217 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_217 goal_217 := by
    have h0 : isConstB dom_217 goal_217 = false := by decide +kernel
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
end S_217
theorem low_217 : Lower dom_217 roots_217 goal_217 4 := S_217.noCircuit
theorem low_218 : Lower dom_218 roots_218 goal_218 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f000000000, 41, 45)] (by decide +kernel) (by decide +kernel) low_149
theorem low_221 : Lower dom_221 roots_221 goal_221 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0, 3, 7)] (by decide +kernel) (by decide +kernel) low_165
theorem low_223 : Lower dom_223 roots_223 goal_223 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc00, 6, 14)] (by decide +kernel) (by decide +kernel) low_177
theorem low_224 : Lower dom_224 roots_224 goal_224 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 18, 19)] (by decide +kernel) (by decide +kernel) low_165
theorem low_225 : Lower dom_225 roots_225 goal_225 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000, 6, 22)] (by decide +kernel) (by decide +kernel) low_193
theorem low_226 : Lower dom_226 roots_226 goal_226 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc, 5, 7)] (by decide +kernel) (by decide +kernel) low_177
theorem low_227 : Lower dom_227 roots_227 goal_227 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000, 9, 25)] (by decide +kernel) (by decide +kernel) low_197
namespace S_228
def pairsG : List (Nat × Nat) := [(3, 7), (3, 35), (5, 7), (5, 13), (6, 7), (6, 14), (9, 13), (10, 14), (11, 15), (11, 43), (12, 13), (12, 14), (33, 35), (34, 35), (37, 39), (37, 45), (38, 39), (38, 46), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 9, 10, 11, 11, 12, 12, 33, 34, 37, 37, 38, 38, 41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [7, 35, 7, 13, 7, 14, 13, 14, 15, 43, 13, 14, 35, 35, 39, 45, 39, 46, 43, 45, 43, 46, 45, 46]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [48426446957831, 12116841868807, 48568231341325, 46222488831758, 12137762983182, 12258024033827, 40870993528621, 13207714860295, 40704144248327, 41962537422599, 41940559990535, 5673803653895, 41794950473479, 45239578864903, 36306049379591, 5639932610317, 12137763049229, 41829327048461, 36305980171021, 36443368858381, 5687174696461]
def xsM : List Nat := roots_228.map (· &&& dom_228)
def goalM : Nat := goal_228 &&& dom_228
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x14de6d04058fe465
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ff000000ff000000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa00008888000088880000555500005555
  | _, _ => 0
def stateW : Nat → Nat
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x65432160654305
  | 6, 0, 0 => 0x654325
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000fc0fc00000000000c3cc3c00000000003323b300000000000cd34f00000000000003030000000000f32cb0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff2020000000000fe8fe80000000000ebcdfd0000000000b77bb700000000005df75f00000000001573170000000000a208a0
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 7 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 7 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 7 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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
  | 4 => 3
  | 5 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcc33711e3b576e7911d71130
  | 5, 0 => 0xe9475e4dddfd62dfdb303c9fd975ad84cec1e1d5bcaa8a54a7be4e76a2db35a4983672418151f4be7f3856a25f9ec3ff578aea253f42ac8c3c6da0a33c08d0233bc75c353b576e792db83c572c66de4114f99a1c0bf0396e058847cc05616d1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x100000000000000000000000000
  | 5, 0 => 0x4000000000000200000000000040000000000000000000000000000000000000000000000000001000000000000100000000000020000000000006000000000000000000000000050000000000002000000000000000000000000040000000000000000000000000200000000000020000000000002000000000000300000000000000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_197 roots_197 5 s ws hint
  | 1 => checkCutEntry dom_185 roots_185 4 s ws hint
  | 2 => checkCutEntry dom_216 roots_216 5 s ws hint
  | 3 => checkCutEntry dom_193 roots_193 4 s ws hint
  | 4 => checkCutEntry dom_145 roots_145 4 s ws hint
  | 5 => checkCutEntry dom_189 roots_189 4 s ws hint
  | 6 => checkCutEntry dom_218 roots_218 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_228 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_197 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_185 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_216 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_193 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_145 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_189 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_218 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_228 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_228 == dom_228) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_228 goalM u ys) : RunD dom_228 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_228 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
private theorem z_3 : ∀ i, 0 ≤ i → i < 0 → (Z 3) i = true := by omega
private theorem z_4 : ∀ i, 0 ≤ i → i < 0 → (Z 4) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 2 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 2 → (Z 5) i = true := z_5_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_0 : ∀ i, 0 ≤ i → i < 1 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z_6 : ∀ i, 0 ≤ i → i < 1 → (Z 6) i = true := z_6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
  · exact fun i hi => z_4 i (Nat.zero_le i) hi
  · exact fun i hi => z_5 i (Nat.zero_le i) hi
  · exact fun i hi => z_6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_228 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_228 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_228 roots_228 goal_228 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_228 goal_228 := by
    have h0 : isConstB dom_228 goal_228 = false := by decide +kernel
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
end S_228
theorem low_228 : Lower dom_228 roots_228 goal_228 7 := S_228.noCircuit
namespace S_230
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (5, 7), (5, 13), (6, 7), (6, 14), (6, 22), (9, 13), (9, 25), (10, 14), (11, 15), (11, 27), (12, 13), (12, 14), (17, 19), (17, 25), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 6, 9, 9, 10, 11, 11, 12, 12, 17, 17, 18, 18, 20, 21, 21, 24, 26, 26, 28, 28]
def r2sG : List Nat := [7, 19, 7, 13, 7, 14, 22, 13, 25, 14, 15, 27, 13, 14, 19, 25, 19, 22, 22, 23, 29, 25, 27, 30, 29, 30]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [23201851315735, 12206500285721, 12120583704327, 6640322878215, 12137762983181, 30906686246413, 9917432795917, 30872562112013, 13284687682317, 12206465751310, 30833974646287, 28690735303955, 3388830322195, 28613510108691, 18704986478867, 28699408666134, 26414235390742, 6649080583702, 11115813344790, 19877580184854, 13220263560974, 6670269681430]
def xsM : List Nat := roots_230.map (· &&& dom_230)
def goalM : Nat := goal_230 &&& dom_230
def NN : Nat → Nat
  | 3 => 2
  | 4 => 4
  | 5 => 24
  | 6 => 13
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfadf679f741cd67c
  | 4, 0 => 0xc8ffc2eb836dfe3274dfdeb14fc2540e
  | 5, 0 => 0xfa9d9133e05b7550d850eaa1cd39c9f0c9c2cb20b762f0afaac2f11eaabbcf99aa3a14f7a9e72701a7a7eaf990b3b74b887f5fa97f95d5884f6731103e49a49327b9bfe12515df97205f4d0c14e17f6b11f81ee9117fcf9b10de97a0090f6918
  | 6, 0 => 0xea902df2c3e14ac6b98e8086b762f0afb41bdfa3aacb8ff092b4184b599be9b221a8620b202fbf561f16380d14e17f6b09e2bbbd
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5f5f5f5f0000000055555555000000005050505000000000444444440000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xcccccccc00000000cccc888800000000c0c0c0c000000000aaaaaaaa00000000a0a0a0a0000000008888888800000000808080800000000077777777
  | 0, 2 => 0xffffa0a000000000ffff000000000000ffaaffaa00000000ff88ff8800000000ff00ff0000000000f0f0f0f000000000f0a0f0a000000000eaeaeaea
  | 0, 3 => 0xffffff0000000000ffffaaaa
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xbce0f4b52504
  | 4, 0, 0 => 0xb524d62da728296d383d6b79bdac5
  | 5, 0, 0 => 0xbce4f62d81393cc0505e727b16d393d89605a7230d4127b020505a6f3096d393d84604e4c1814167b0415b4e4f6158169c9e65b524f629ad3941ec605a927b16d3945ec6
  | 5, 0, 1 => 0xb4e4f73181693cc15b4e4d6298169b0625b4ded62dad393d866b4e4f61dad393d886
  | 6, 0, 0 => 0x1693d815b4e4f6b1b169c9ec6b4e4f61981393d805cda727b18169c983505a6f6096d393d8b6b4e4f6298169c9ec505a727996d59c9ec6
  | 7, 0, 0 => 0x169c9ec5
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e7fff30000000003e7327000000000030430700000000000c3027000000000033cf18c0000000000e3cf8300000000001fc07f0000000000003fff
  | 0, 1 => 0xc30e730000000000c30c030000000000000070000000000018cd8f000000000018000c0000000000000c0300000000000000000000000003fff3fc
  | 0, 2 => 0x3ffc00c0000000003ffc0000000000003f8ff8f0000000003e03f830000000003e03f8000000000031c307c000000000318300c000000000018cdff
  | 0, 3 => 0x3ffff800000000003ffcd8f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2e7eb620000000002862260000000000286226000000000028622600000000001309188000000000061c90200000000000f405700000000000036bd
  | 0, 1 => 0x2cf6e770000000002cf4c5700000000028e2675000000000179dd9f000000000118149d0000000000494c1700000000000804150000000003b6b3e8
  | 0, 2 => 0x3ffdddf0000000003ffc9420000000003f9ffbf0000000003f9ffbf0000000003f0bfa800000000039e36fd00000000039836bd0000000003ffffff
  | 0, 3 => 0x3ffffea0000000003ffdddf
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 26 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 16 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_16 : ∀ i, 16 ≤ i → i < 26 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 10 16 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 26 → wireDOK i = true := (range_split wireD_ok_all_0 wireD_ok_all_16)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 26 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 26 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 9
  | 5 => 83
  | 6 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe2ad81f89d02f01271108a34533586df508ba2f1466d415d435be4ce1f16380d1278742f
  | 5, 0 => 0xcce2aacdc459b9f3c3e14ac6b98e8086b41bdfa3b2b1ba1eae08a91fac6d0390aacb8ff0a78f08149dcd98c69d4bf3ff992ad461989ce8d7974979bd9348e19492b4184b9069c14a8fd54a878f9570a78c461a4b84691f648033d1dc7f5dffb97f482aa17d2e058d7cfbddfb7a04c1c1778f0ba96ec079dc6caf61d76bf2120f62f720365f9423af5e2e0e30599be9b2569c8b9056832b8c564c935655e50f0853b9c92352b9fb644fa971294bb75dea3b1e5a1b34b0cb8f34868e87340a50943216e1eb2fe39c9c2c3561912bf9d69a258c480e21c99be521a8620b202fbf561f16380d1e29e5df13195c250d59fc0a09e2bbbd090d6eb4055409fa042f0bce
  | 5, 1 => 0xfeb6f4a5f65e095df53d8cc4f51082ecefe60341eea19148ee3af611ea902df2e6a1530fe39fa026e269044addad7359dc072e4ed8f0e129d5d7a2ced36f260fceef2316ce900a5ece52c4fa
  | 6, 0 => 0xe39fa026e269044ad5d7a2ceceef2316a78f08149dcd98c6974979bd8fd54a877f5dffb962f72036569c8b90564c935634b0cb8f2c356191258c480e1e29e5df0d59fc0a090d6eb4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x300000000000020000000081100000000000000200000000000010000000000000000000008110000000000000000000000081100
  | 5, 0 => 0x60000000000002000000000000500000000000040000000000004000000000000100000000000040000000000000000000000000000000000000000000000000004000000000000600000000000030000000000003000000000000300000000000040000000000004000000000000600000000000040000000081100000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000500000000000000000000000003000000000000400000000000030000000000002
  | 5, 1 => 0xc91000000000000003000000000000000000000000060000000000006000000000000300000000000010000000000002000000000000300000000000040000000000000000000000000700000000000030000000000003000000000000000000000401030000000000000000000000000600000000000060000000000004000000000000400000000c91040000000000002000000000000000000000000000000000000003000000000000300000000000020000000000001000000000000300000000000060000000000000
  | 5, 2 => 0x84103000000000000100000000000020000000000005000000008010600000000000070000000000004000000000000300000000000000000000000000000000000000400000000000000000000000003000000000000600000000000030000000000002000000000000300000000000000000000000003
  | 6, 0 => 0x60000000000003000000000000300000000000040000000000003000000000000000000000000060000000000000000000000000600000000000030000000000004000000000000300000000000040000000000000000000000000600000000000000000000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_205 roots_205 5 s ws hint
  | 1 => checkCutEntry dom_217 roots_217 4 s ws hint
  | 2 => checkCutEntry dom_213 roots_213 4 s ws hint
  | 3 => checkCutEntry dom_212 roots_212 5 s ws hint
  | 4 => checkCutEntry dom_209 roots_209 5 s ws hint
  | 5 => checkCutEntry dom_113 roots_113 4 s ws hint
  | 6 => checkCutEntry dom_216 roots_216 5 s ws hint
  | 7 => checkCutEntry dom_145 roots_145 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_230 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_205 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_217 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_213 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_212 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_209 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_216 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_145 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_230 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_230 == dom_230) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_230 goalM u ys) : RunD dom_230 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_230 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 2 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 2 → (Z 3) i = true := z_3_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 4 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 4 → (Z 4) i = true := z_4_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 16 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_16 : ∀ i, 16 ≤ i → i < 24 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 8 16 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 24 → (Z 5) i = true := (range_split z_5_0 z_5_16)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_0 : ∀ i, 0 ≤ i → i < 13 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 13 0 = true)
private theorem z_6 : ∀ i, 0 ≤ i → i < 13 → (Z 6) i = true := z_6_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_0 : ∀ i, 0 ≤ i → i < 1 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
private theorem z_7 : ∀ i, 0 ≤ i → i < 1 → (Z 7) i = true := z_7_0
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
  · exact fun i hi => z_4 i (Nat.zero_le i) hi
  · exact fun i hi => z_5 i (Nat.zero_le i) hi
  · exact fun i hi => z_6 i (Nat.zero_le i) hi
  · exact fun i hi => z_7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_230 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_230 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_230 roots_230 goal_230 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_230 goal_230 := by
    have h0 : isConstB dom_230 goal_230 = false := by decide +kernel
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
end S_230
theorem low_230 : Lower dom_230 roots_230 goal_230 8 := S_230.noCircuit
namespace S_231
def pairsG : List (Nat × Nat) := [(33, 35), (34, 35), (37, 39), (37, 45), (38, 39), (38, 46), (38, 54), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [33, 34, 37, 37, 38, 38, 38, 41, 41, 41, 42, 42, 44, 44, 49, 49, 50, 50, 52, 53, 53, 56, 58, 58, 60, 60]
def r2sG : List Nat := [35, 35, 39, 45, 39, 46, 54, 43, 45, 57, 43, 46, 45, 46, 51, 57, 51, 54, 54, 55, 61, 57, 59, 62, 61, 62]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [58489875344675, 45244160880167, 58451102678329, 66181992234557, 66229018764094, 46429489276707, 42031191566115, 63952703597347, 46339109825827, 46326527963939, 58524201072163, 45243876391203, 40828784556835, 64000015347239, 58524117122343, 45321505088299, 46369090250539, 46408014706987, 63961629080363, 45239783336749, 58438335740199, 42005471765302]
def xsM : List Nat := roots_231.map (· &&& dom_231)
def goalM : Nat := goal_231 &&& dom_231
def NN : Nat → Nat
  | 4 => 15
  | 5 => 49
  | 6 => 17
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf544ed96e60323e5dee1141cbe5ff8d5b9f7963bad96e7e3a27feb7b92e07b086609d5aa5a5a77ad3570f9cc313095d827935ea307123ef403d1e663
  | 5, 0 => 0xfe09cbabfd84fcfffd6c504afc1f7dcce8b0a7c1e05280a9dbed3bd2d4369f1ad3f513bcd129852fca328ef0c96e5373c5ee96e7c5a1e8b3c3c729e0bfed88b2bf86c5ecbbea86bdb9f7963bb9810f83b719226cb4141862b359b6c2b0869eebaab687d4a4c1e843a1333a7999ddc6059679e01092e980a9922816778f5b312683db9f6d76258d7a71399c1b6dab8bdf69fc827b68f98cb25ad6ddab4efe62243b00297d3570f9cc2b4ae6582750450a214b86ff1ba5e9e2169ce0f10a6231590854d8be
  | 6, 0 => 0xd4369f1ac5ee96e7c3c729e0be37fa2fb433ea05b393d88aae66e979aa8f4c3c8ec3435871399c1b57ee725237e8d8272f061eb42dbe91350b87d7e6048b280d009e3c06
  | 7, 0 => 0xbe37fa2f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888880000000055555555000000004444444400000000333333330000000022222222000000000f0f0f0f0000000000ff00ff000000000000ffff00000000
  | 0, 1 => 0xcc00cc0000000000c0c0c0c000000000c000c00000000000bbbbbbbb00000000aaaaaaaa00000000aaaa888800000000aa00aa0000000000a0a0a0a000000000
  | 0, 2 => 0xee00ee0000000000ecececec00000000eaeaeaea00000000e0e0e0e000000000e0c0e0c000000000dddddddd00000000cccccccc00000000cccc888800000000
  | 0, 3 => 0xfaaafaaa00000000f8f8f8f800000000f0f0f0f000000000f000f00000000000eeeeeeee00000000eeee000000000000eecceecc00000000eeaaeeaa00000000
  | 0, 4 => 0xffffcc0000000000ffffaaaa00000000ffffa0a000000000ffff888800000000ffff000000000000ff88ff8800000000ff00ff0000000000fcccfccc00000000
  | 0, 5 => 0xfffff00000000000ffffcccc00000000
  | _, _ => 0
def stateW : Nat → Nat
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2489d44b59dd44b256169444b58e17591d6385444b59217912d6386038b596144e2d6389e44b575a5d12d6375744b58d75112d6385344b5a6144e2d637574475
  | 5, 0, 0 => 0x8e17dd44b68e17512c769e17513cb68dd44f2c968e27512c7602385d6c758e175444b68dd6d744b602375744b502985d44b58e175944b68e17912c768e17512c3602384b10258e175140b60238511825
  | 5, 0, 1 => 0x21751180502385444b58e175130b602585d44b58e175844b68e175644b69217512c768e174e2c7602374b10158e17512c568e175544b602375118158e175744b68e175b44768e171138b68e17512ca6
  | 5, 0, 2 => 0x2485d44b59617512c868e1751247685d6da44b68e144e2c8602385d184502385d2c4502785d44b502344b081502174b10058e175244b602385d44658dd7112c968e175b44b68e175134b68e16d444b6
  | 5, 0, 3 => 0x8e181d44b6
  | 6, 0, 0 => 0x2385d44658e175b44b602385d44b50217512c058e175c44b6a2385d44b68e17512c660237512c158e17512c768e17513cb69a385d44b68e175138b68e17512c968e17512c468e17512c860238512c25
  | 6, 0, 1 => 0x2385d2c45
  | 7, 0, 0 => 0x2385d44b5
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e73c720000000000c30c7200000000033cf38d000000000018c38d0000000000e3cf8300000000001fc07f0000000000003fff
  | 0, 1 => 0xc00c000000000000000070000000000000000000000000033cf38d000000000018c38d000000000018c0000000000000000380000000000018000c
  | 0, 2 => 0xc00f800000000000db0c7e000000000018c3fd000000000018007c00000000000000700000000003e73c720000000000c30c720000000000c30000
  | 0, 3 => 0x318f38d00000000031c307c00000000031c307c00000000030030000000000000dbcfff0000000000dbc0000000000000c30ff20000000000d8cf8d
  | 0, 4 => 0x3ffcc000000000003ffc38d0000000003ffc00c0000000003ffc0000000000003ffc0000000000003e03f800000000003e03f800000000003c33c72
  | 0, 5 => 0x3fff0000000000003ffcc72
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4944970000000002862860000000000286286000000000013093080000000001309308000000000061c68300000000000f40570000000000003dbf
  | 0, 1 => 0x2c02ca000000000028e28740000000002802820000000000179d79f000000000179d79f000000000179c6970000000001709788000000000118111c
  | 0, 2 => 0x3f0bfa80000000003df7dff0000000003ffffff00000000039e397c00000000039e397c0000000002cf6cf70000000002cf6cf70000000002cf44d7
  | 0, 3 => 0x3f9ffbf0000000003df7dff00000000039e397c00000000039039280000000003ffffff0000000003ffc2400000000003ffffff0000000003f9ffbf
  | 0, 4 => 0x3ffeee00000000003ffd7df0000000003ffd35c0000000003ffc6d70000000003ffc2400000000003f9ffbf0000000003f0bfa80000000003df7dff
  | 0, 5 => 0x3fffb680000000003ffeef7
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 42 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 16 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_16 : ∀ i, 16 ≤ i → i < 32 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 16 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_32 : ∀ i, 32 ≤ i → i < 42 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 10 32 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 42 → wireDOK i = true := (range_split wireD_ok_all_0 (range_split wireD_ok_all_16 wireD_ok_all_32))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 42 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 42 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 10
  | 5 => 39
  | 6 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe3217810b94488a6b5f7eac6a1e44a569fb31efe7e8251846c78305163a7018940ddcc77109a5b42
  | 5, 0 => 0xfa7bfd33f69a2bdced25249fe3217810d4844b95c56ee521c2834b5cbe37fa2fb92500eab5f7eac6b433ea05a716f0c198e34d7495a507ef92e831588ec343588e1dac5584bf332e6e49e51363faa34d57ee725255a449525596fb6c55719fa547deea913d3de73c3bd8c2aa3adc93332f061eb42dbe91351e531086153c1350137071a308846f4a05ecae70048b280d0350b0fc00fff5f6009e3c06
  | 6, 0 => 0xec3bca35e9a78c85b0753b33a716f0c195a507ef903cc33f79aa470963faa34d45025efc3bd8c2aa1f3caa08153c135015328dd800fff5f6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x100000000c51000000000000000000000000000100000000c1102000000000000000000000000000000000000001000000000000000000000c9100
  | 5, 0 => 0x20000000000000000000000000000000000000010000000000000000000000000000000000000020000000000001000000000000000000000000020000000000003000000000000200000000000010000000000000000000000000100000000000010000000000002000000000000200000000000000000000000002000000000000100000000000020000000000000000000000000100000000000010000000000000000000000000200000000000000000000000002000000000000200000000000000000000000002
  | 5, 1 => 0x1000000000000400000000000020000000000001000000000000000000000000020000000000000
  | 6, 0 => 0x2000000000000000000000000000000000000002000000000000100000000000020000000000001000000000000200000000000020000000000001000000000000100000000000010000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_215 roots_215 5 s ws hint
  | 1 => checkCutEntry dom_218 roots_218 5 s ws hint
  | 2 => checkCutEntry dom_211 roots_211 5 s ws hint
  | 3 => checkCutEntry dom_157 roots_157 4 s ws hint
  | 4 => checkCutEntry dom_149 roots_149 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_231 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_215 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_218 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_211 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_157 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_149 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_231 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_231 == dom_231) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_231 goalM u ys) : RunD dom_231 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_231 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
private theorem z_3 : ∀ i, 0 ≤ i → i < 0 → (Z 3) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 15 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 15 → (Z 4) i = true := z_4_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 16 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_16 : ∀ i, 16 ≤ i → i < 32 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_32 : ∀ i, 32 ≤ i → i < 48 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_48 : ∀ i, 48 ≤ i → i < 49 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 1 48 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 49 → (Z 5) i = true := (range_split (range_split z_5_0 z_5_16) (range_split z_5_32 z_5_48))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_0 : ∀ i, 0 ≤ i → i < 16 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_16 : ∀ i, 16 ≤ i → i < 17 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 1 16 = true)
private theorem z_6 : ∀ i, 0 ≤ i → i < 17 → (Z 6) i = true := (range_split z_6_0 z_6_16)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_7_0 : ∀ i, 0 ≤ i → i < 1 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
private theorem z_7 : ∀ i, 0 ≤ i → i < 1 → (Z 7) i = true := z_7_0
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
  · exact fun i hi => z_4 i (Nat.zero_le i) hi
  · exact fun i hi => z_5 i (Nat.zero_le i) hi
  · exact fun i hi => z_6 i (Nat.zero_le i) hi
  · exact fun i hi => z_7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_231 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_231 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_231 roots_231 goal_231 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_231 goal_231 := by
    have h0 : isConstB dom_231 goal_231 = false := by decide +kernel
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
end S_231
theorem low_231 : Lower dom_231 roots_231 goal_231 8 := S_231.noCircuit
namespace S_232
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (3, 35), (5, 7), (5, 13), (6, 7), (6, 14), (6, 22), (9, 13), (9, 25), (10, 14), (11, 15), (11, 27), (11, 43), (12, 13), (12, 14), (17, 19), (17, 25), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (34, 35), (37, 39), (37, 45), (38, 39), (38, 46), (38, 54), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 6, 6, 6, 9, 9, 10, 11, 11, 11, 12, 12, 17, 17, 18, 18, 20, 21, 21, 24, 26, 26, 28, 28, 33, 34, 37, 37, 38, 38, 38, 41, 41, 41, 42, 42, 44, 44, 49, 49, 50, 50, 52, 53, 53, 56, 58, 58, 60, 60]
def r2sG : List Nat := [7, 19, 35, 7, 13, 7, 14, 22, 13, 25, 14, 15, 27, 43, 13, 14, 19, 25, 19, 22, 22, 23, 29, 25, 27, 30, 29, 30, 35, 35, 39, 45, 39, 46, 54, 43, 45, 57, 43, 46, 45, 46, 51, 57, 51, 54, 54, 55, 61, 57, 59, 62, 61, 62]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [66160684505389, 48555498223373, 53962945011219, 58524117183251, 12206988799251, 63798419858198, 28609785249302, 46201434410283, 12271664829227, 10144917100851, 23168062000903, 66220812877063, 12284078790157, 3385276439309, 48559908664845, 41829696092941, 46283408752141, 13220650354446, 6825578010894, 10016804184846, 23202051337753, 6812003539734, 42039761504046, 23137680435987, 58532706462998, 45184029954841, 23180831234366, 41971311130894, 45244195872291]
def xsM : List Nat := roots_232.map (· &&& dom_232)
def goalM : Nat := goal_232 &&& dom_232
def NN : Nat → Nat
  | 3 => 3
  | 4 => 17
  | 5 => 50
  | 6 => 158
  | 7 => 240
  | 8 => 25
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x829bc09a39c3518b00c05386
  | 4, 0 => 0xfa5ee404ef8a2217ecc67aa8e05f0880cba5b474c7ff93fec3b339d3c06956adbf987e5fbecdeaa6b8ea86a1b35ff0dbacc407635e01fc4651e4a43f301a19921a946817
  | 5, 0 => 0xfbe479f8f6cf46d5ed55e239eaed8590ea15fe9ce99579d1dfa0d116dd1a5b1cdc811d7bda3e209bd0bf8f9cce3960bbcd416756cb8b2648c8373744c7330849b8dbf078aa0fc3c39b1dd2be9284401c91df886e8f0004c1803410d87c7c2c5a7ae71a677ab9b5f07575d3e86e0063946d6df2335f7e29554dd4c0d24dc6cdca47c8350f4219968a3ebfb3753b9c9a303a811f82347d00793299343727daf747240e7f1c233e79a21a077bf216bdea0511c7c42a0a8121e80a5936e005b67ab30489a892031faaaa
  | 6, 0 => 0x6456da70640ae2fd63aef8ce62a0e51562564a4f602bb2d35e847b5058dd768e56803d4a557784d6540e8d8f4f8b1b0d4d08351d4ce69ba94c272b804a530523494735504858573a47a969a6466a8462466a11ac45d63c9843f41d39421efd33418147613a728eb638ab27093895e653380892c336db17c735c3171d3582312933725b2e329818b02f3679eb2f364e4c2ceb23a229676491279dd74923bab69823a8da9420448ff31d815c911b8989a619bab7be18917f94188635af16e53d67168d303e167b58e8151b48d31182c6e910baeea50c76b2fc0b3fba2008d38c9608024c26070b6e2705d2cb9502f2e5b202d338cd0237290401271ba700412c3d
  | 6, 1 => 0xcd9bd94dcbb87a08ca148944c8897092c476406ac406c3f6c0aefa8cbf625b31beee72e6bcf80b4bbc77fd23bb514704ba522d4db6df6e11b63ea31cb6187b80b5d9cc9cb4081b57b354e1c6b12e1caeb0499080afedb434ae7a07f8ad2c0b55aa4ba25ea76b4f4da57e47e7a010042b9eaa44479e6da99a9c8b5c7e9c4f9bc39b52b2589a78a26b9a158b9b97a3ebd5967933609522500393b965b78bb1328c8ae435ad8a7a9db8888e78d487fc07738577d88583b6318780f382ad809566177ca473a97bc583277976ef1679245e397873463277d80d1676fe8e63738bcf2772eb043270e541f0703fc0846e02eec26c383a70689eda7666e4cb6d65fdfdb1
  | 6, 2 => 0xfe6faf54fd6000eefad3ffe0f9f0e2f7f9e348d9f997bd61f6b5bc52f67b5be8f5dd3d9ff5c605cbf4fbad49f3431f07f0ffaaaeefa703a7eeb6c0aeee813f2cee60f2f9ee39e296ebe2db01eaae6125e9a06d57e521b1c7dd8ac6c1dd3bba32dc530cc6dc52b190da951939d52c7513d2b65212d000bef7
  | 7, 0 => 0x3fd89f2f3d9cd9ed3cc11777391c69b538495668376a4f693661bf2536209e1534bca48e33c0c90032db8bcc32ba0bc3313507a63092a0e22ff00c9c2cfda1512b5379482a9cb8fe24f1d90e226d9e5f225227cd21f40ce020bd10b42039fdd71feab86f1d42c60e1c8d2d2f1c1160c61c02e4e51ae554351a28899f19b15e6819728323194d07b418bc18ae17c2485d1742223f174164871703b38d159b56a6155b0707147ef8371444561113b478a2128177ed11c9fc5910af5719106602d20ecd7e060eccb7400e62c7b30de1f81f0d359d660c23ba7d0b8daa5b0aeb161507540f0806c8af810626d891046cf47e02fbbdeb02f5fddb0253480f00f26ece
  | 7, 1 => 0x878389bf861a5c8185b3ccb1857f377784fccbd184d2c17584135e9583b31a7d82e694cb8124f5e780b185227f2d59fd7f1e4fa97c1b05047b4367897a5ac63378e4f5a278ba6f2e779b444e7663a7c6764d3db5748bed8272675a3b71e3fb2171a8d4f070e422b0708219686f321f156d5d4dc16cb455396a866f276999900368f8c50e6722ad00664b1a33664a2e4d64ede015644d15206131850560c081b76013f4555fecffb25e6214035a44828157c46348560409b2555e780a54bb116253fc1e2652d41b9452c6dafb516466394f85907a4f1c75a54cae6cf64ca3de694c8d80f448bfad1f47c0936846cd9c5045d1eda1440fed9243cfd022417604ab
  | 7, 2 => 0xcad7f953ca1e5d15c9ad816cc98e47ffc8357a45c629c73fc5ca4838c58557c3c060a091bfa320febf75efa6bebd2cbbbdf9dc12b981579cb940c30cb51da5ecb19e29acb0b62913b0b06ff8af99e6ccaf359018aef48215adf473f8ada97aa9ab7128a0aa70fe3da99d0106a9536d8da906a98fa8fdcabba8fc3611a837e8f9a64e8b36a5ef21d7a1a94993a185d9499e2954c09d3b975e9c08a19f9bed4a379b4c7f429b237b579a8d182a9a31aaa699d4553f9839f57d967edfc8956af0e494ea21509477c98792a935379244de83924276378f0950aa8ed4acb68d4f66ca8c6c5e0d8c0b847c8b9a7c8c8b3625d88b3305c98ac1d328895dd9a188a3b6dc
  | 7, 3 => 0xff89d50dff257e59ff123350ff0a3806fee14d72febb539efdf4a2a0fbadfa39f8ec2452f7a272fef4da989ff4c886ecf4643038f3c7c120f1dccc71ef2e9b0feecba126edacebacece124ddec58a0dbebed4b1aeb500845ea5d0618e9e3dfc4e6a45857e5f93c5de4ee680be4386609e1f09bdde1edd638e17cf3aadd44ebefdbff73e2db2c04c2db27b5cbdae1e332da067d68d99ad6ebd80e38fad753c3f4d6363344d175aa0ed111535ad0bc3a17ceca0d03cdef810bcd52d7cdcb78c448
  | 8, 0 => 0xf92dd199f61649e1eab44034d43a869fc68acfd0c0a94172c02871deba47a138b749d50ab158ad0fb03b1c5fa42346309437159c8f8b65ae8302b3d677cbd18262a89ff744efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360242a74e0196926bf
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f00ff00ff00ff00ff0000ffff0000ffff0000fafa0000fafa0000eeee0000eeee00005f5f00005f5f000055550000555500000fff00000fff
  | 0, 1 => 0x505050505050505044444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c373737373737373733333333333333331f1f1f1f1f1f1f1f0f3f0f3f0f3f0f3f
  | 0, 2 => 0x770077007700770066666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a5577557755775577555555555555555555445544554455445500550055005500
  | 0, 3 => 0xa0a0a0a0a0a0a0a0a080a080a080a080888888888888888888888888888800008888888800000000888880808888808080808080808080807777777777777777
  | 0, 4 => 0xaaaaa000aaaaa000aaaa8888aaaa8888aaaa8080aaaa8080aaaa0000aaaa0000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa00aa00aa00aa00a8a8a8a8a8a8a8a8
  | 0, 5 => 0xbbbbbbbbbbbbbbbbafafafafafafafafaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0a0aaaaaaaaaaaa0000aaaaaa00aaaaaa00aaaaa888aaaaa888aaaaa0a0aaaaa0a0
  | 0, 6 => 0xcccc8080cccc8080ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc00cc00cc00cc00c8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0c800c800c800c800c0c0c0c0c0c0c0c0
  | 0, 7 => 0xcccccccccccc8080cccccccccccc0000cccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0ccccc000ccccc000cccc8888cccc8888cccc888800000000
  | 0, 8 => 0xeaeaeaeaeaeae0e0eaeaeaeaeaeac0c0eaeae0e0eaeae0e0e0e0e0e0e0e0e0e0ddddddddddddddddcfcfcfcfcfcfcfcfccccccccccccccccccccccccccccc000
  | 0, 9 => 0xf0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f000f000f000f000eeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaaee00ee00ee00ee00ececececececececeaeaeaeaeaeaeaea
  | 0, 10 => 0xf8f8f8f8f0f0f0f0f5f5f5f5f5f5f5f5f3f3f3f3f3f3f3f3f300f300f300f300f0f0f0f0f0f0f0f0f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0
  | 0, 11 => 0xfafafafafafafafafafac8c8fafac8c8faf8faf8faf8faf8fac8fac8fac8fac8faaafaaafaaafaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0
  | 0, 12 => 0xff0fff0fff0fff0fff00ff00ff00ff00ff00f000ff00f000ff00aa00ff00aa00ff00a000ff00a000fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfc00fcfcfc00
  | 0, 13 => 0xffccff80ffccff80ffcca080ffcca080ffc8ffc8ffc8ffc8ffaaffaaffaaffaaffa0ffa0ffa0ffa0ff88ff88ff88ff88ff55ff55ff55ff55ff33ff33ff33ff33
  | 0, 14 => 0xffff5555ffff5555ffff5500ffff5500ffff3333ffff3333ffff0f0fffff0f0fffff0000ffff0000fff0fff0fff0fff0ffccffccffccffccffccff88ffccff88
  | 0, 15 => 0xffffc0c0ffffc0c0ffffaaaaffffaaaaffffaa00ffffaa00ffffa0a0ffffa0a0ffffa080ffffa080ffff8888ffff8888ffff8888ffff0000ffff8080ffff8080
  | 1, 0 => 0xffffffff00000000ffffff00ffffff00fffffcccfffffcccfffff0f0fffff0f0fffff0a0fffff0a0fffff000fffff000ffffccccffffccccffffcc00ffffcc00
  | 1, 1 => 0xfffffffffffff000ffffffffffffa0a0ffffffffffff8080ffffffffffff0000fffffffff0f0f0f0
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 60
  | 9 => 52
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x7c66474147c66483f47c6646414
  | 4, 0, 0 => 0x7c6641302c582663e302d5736a61302d5736a57302d5897c6648415796a53302d57c6641302b57c663f302d5826640302d58b7c6648415736a58412d57c6648413d5877366451d5797053412d57c663e302d5736a53322d5
  | 4, 0, 1 => 0x736a53483d5
  | 5, 0, 0 => 0x8b7c6641302d6876e6653412d688736a534c1d6877c7366484167c66413d302d6877c6641332d68c826641302d673705341382d6008773664114587736a59302d6877b66534122689826641302d688736a59412d6877a6653412860087825341225877c665341226
  | 5, 0, 1 => 0x87736644241d687836553412d6836653413d2d68773665333226736a533d302d600877c66332d5877a66533b2d689736648411f687736a53332d687665341392868773664841286736648413d1f6897c6641302d6878266534129687736630281d67a6653412d1c6
  | 5, 0, 2 => 0x877c665f49416877365302d1d6736a53412d1c6877c6a53412d6878253412d226008773665316587847366481d68a786653412d6877c6f53412d600877c6648415736653483d1d6897a6a53412d6008773662d0c587736a53484168773533c211d689786653412d6
  | 5, 0, 3 => 0x736a53302d1b687736a53481d6
  | 6, 0, 0 => 0x8778736653412d700877366412d0960087766653411260087534112060560087826641302d60087736c53210a6877c665349412d700878266412d0768773534d412d22700876662302d05687737153342d1f700876653412d0260087735f411f0668786735341211d78773715f53342d70087846650412d6
  | 6, 0, 1 => 0x87736653412d1a700876644412d05600877c66532d0a600877366332d1f6008773534d412260087736c41210768773665341261f787736553412d1d700877366622d0d687847a6653412d700877365534112600877366442d1d687826653412d27700877353120a0668773665d53412270087736a534c1d6
  | 6, 0, 2 => 0x876653412d03687736653332d1d70087736656410f60087736a534112689736a53412d1d700877371342d0768773665339342d70087736653331260087735a532d0a600875a53412d05687736a53412d187877c665341342d7877a736a53412d7877c665341372d7877366533c2d1d7008773411207066
  | 6, 0, 3 => 0x877353413c2d2170087827153412d68785826653412d7877c716653412d787847366302d1d700876653412d0468773705341392d7877353412d1d17700876653412d006008766534c1d05600877c6641302d687736a5953412d787736a5341302d700877362302d06600877c66412d076008773665341116
  | 6, 0, 4 => 0x87736a53302d1d700877366412d086008773664c1d07687826653412d1d700877344412d0668784806653412d78782736641302d78782816653412d700878266534112687736653413a2d788736a53412d1d700877c53412d0668773666053412d70087662d0a070560087534a412d05687736653362d1d7
  | 6, 0, 5 => 0x8773534c1d0668773665c53412d78773665348411d787736a5f53412d700877365532d0a60087736662301268773665341221e78773724d412d1d70087734a412d0760087532d0a060568784665341392d78784736648412d7008773724d41126008773664f411260087736648411f68773665341281d7
  | 6, 0, 6 => 0x8773665341221f700876653332d0560087836653412d68773665f53412270087786653412d60087737153341260087732d0a0706600877366302d206008773665f411560087412d070605687826653413a2d78773665f49411f700877c665f412d6897a6653412d1d700877353413521687736a53412d1f7
  | 6, 0, 7 => 0x877c666353412d78773665333312d787736d6653332d70087735a53411268773665334332d7008773665f1f0a60087736644411260087736a532d0a68773665341372d70087665f411f056877c6653412d1d70087736541302d6877c736641302d787817c6653412d700877c665341126008773695341106
  | 6, 0, 8 => 0x87736653481d68773716653332d78773665e53412d700877c665f411f600878266532d0a67c6653413d2d1f787736659302d1d787736653412d2770087846652412d688736659412d1d70087736a412d07687736653412d25787736641332d1f7877a7366534c1d700876653120a0560087736653430e6
  | 6, 0, 9 => 0x8773724d2d0a600877354532d0a600877366534c18600877e66534128600877353332d06600877366534113600877366120a07687846653413c2d7008773664122076877366533b2d1d7008773534a4112687736641302d28700877366532d0b6008766411207056
  | 7, 0, 0 => 0x87867366412d0770000877366534c1d60087736653342d0a70087847366532d0a7008766534d412d05700877c6653412d1f787736653412d1d188877a736653412d1d80087665341342d0570087736641302d1f70087736653413c2d7008782736653412d7008773665b53412d70087736653412d2a70087867353412d217008766534c412d057
  | 7, 0, 1 => 0x8773665341352d70087736653411d127008773665341332d700877366534f412d7877366534d4c412d8878473665341342d887736c665341302d80087736653412d0e78773716653412d1f80087847e6653412d700877366534d2d0a70087817366534112787736653412d120a800877366534112077877371665f53412d80087736c665341127
  | 7, 0, 2 => 0x87736641342d0778773665653412d128008773664c412d0778773665953412d1d800877f736653412d700008773662d0a07600877353412d1f06700008773534a412d68773665341302d1d8877e736653412d0a88777736653412d1280087735f53412d06700877366412d0706700008766412d070560087736653412e2d700877366534130127
  | 7, 0, 3 => 0x87666253412d057877e736653412d21800008753412d06056008773664d41302d700877d736653412d7008773665341120a7008773665341362d787736653412d0a07887736c6653412d0a8878673666253412d887736653412d21128008784736641302d7008773664d412d0770087736653412d18700877a736653412d700877366534b412d7
  | 7, 0, 4 => 0x8786736653412d128877e73665341392d88773726653412d1d8008773665f412d1f700877366565341127008773665341120f70087847353412d0670087736a53412d1d700877372665341127000087736553412d600877c736653412d7008773534c412d0670087747366412d07787736653412d1f12800008773532d0a06600877773665341127
  | 7, 0, 5 => 0x87736653411f12700877366532d120a787736c6653412d1f80087736653412d227878173665f53412d8008773665f534112787736653412d1206800008773412d0706600876653412d120570087736766412d0778773665341302d2188773665343412d12800877366534121127008773665352412d70087737166412d077008773665344412d7
  | 7, 0, 6 => 0x878673665341127008773665350412d78786736653412d078877366534d412d12800008773665f411f60087736653302d1d7877c736653412d1f800877e7366532d0a7000087736a53412d68773726653412d0a88773665341342d12887736653412d1f1d8000087736653332d6008777736653412d78773665f53412d1d88781736653412d1f8
  | 7, 0, 7 => 0x8780736653412d7008773665341120670087736253412d067008773665341121070000876653411205600877366412e2d07700877366412d1207700876653412d07057008773665341211d7877e7366534d412d80087736653412d287008773665343411278786736653412d1d887736653412d210a8877e73665341342d80087736653412d0f7
  | 7, 0, 8 => 0x878473665341127008786846653412d70087736653302d0a700877366532d1d0a70087736655532d0a700877366534c4112700877e7366412d07787736653412d1f0a800877371534d412d7000087736653120a60087665341302d05700876653412d1d0570000877366534122600877366532d0a0770087736c66532d0a78773665f53412d0a8
  | 7, 0, 9 => 0x87736c66412d07700877353412d1206787736b6653412d1f8877366534d412d1d8000087826653412d68786736653412d0a8877366534134302d887817366534d412d800877366534d411278784736653412d1d88773716653412d128008773665348412d70087736c53412d217008773665341392d70087736653412f2d700877366534134127
  | 7, 0, 10 => 0x87736642412d07700008773724d412d600877e7353412d0670087736641302d07700877366412d1d07700008773664f412d6008775736653412d787736653412d211f80087736866532d0a787736653412d0a0680087817366412d07700876653412d0a0578773666253412d1288773665f53412d218000087736641120760087736653412d0d7
  | 7, 0, 11 => 0x8773534112066878673665f53412d800876653412d2105700877353412d070670087736653412d1570087736653413b2d700877366534e412d70087737266532d0a7000087736662302d6877366534d412d0a800877371665341127000087736c53412168773665349412d1f8877e73666453412d88784736653412d0a88773696653412d128
  | 7, 0, 12 => 0x87736653412d1f068000087737153342d6008774736653412d700876653412d1f057008773696653411278784736653412d2180087736653412d2678773665f53412d0680087665f53412d0570087735341302d06700877353412d1d06700877366532d210a78786736653412d1f80087736662534112700877366412d0a0770087817353412d067
  | 7, 0, 13 => 0x8781736653412d12800877366412d2107787736653412d120780087736653412d197000087736644412d68773665341342d1f8008773665341120e700877366534c2d1d78773665f5341342d80087736653412d207877366534c412d1f800877366532f2d0a700877366532d1f0a7008773665351412d70000877c6653412d6008773665f532d0a7
  | 7, 0, 14 => 0x877e73665341302d8877e736653412d1d800877366532d0a0670087736653412d01700877366412d1f0770087736653412d23700008766532d0a0560087757366532d0a700877e73665341127877e736653412d07887867366534c412d88773665341302d12887736653412d1d128000087735a53412d60087867366532d0a700877353412d0a067
  | 8, 0, 0 => 0x87736653412d06700876653412d0568786736653412d787736653412d1f78773665f53412d787736653412d2178773726653412d787736653412d0a78773665341302d787736653412d1d78781736653412d700877366534112687736653412d07787736c6653412d7877e736653412d787736653412d127
  | 8, 0, 1 => 0x8773666253412d700877353412d0668773716653412d700877366412d076877366534d412d78773665341342d78784736653412d7877366534c412d700877366532d0a6
  | 9, 0, 0 => 0x87736653412d6
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe3cf8338f3f070001fc07f07f00ff000003fff000ffff0000033fd000fbff000000fff0003fff000003ff3000ffe7000003c72000c4e0000000fff0003fff
  | 0, 1 => 0x3043070c10c0e0000c30c7230c04e0003ffff8ffffff1f003df3c0ef7cfc1f003ffff8ffffc7180033cf38dcf3c318003e7ff83f9fff07000ffcf8f3ff3f1f
  | 0, 2 => 0x3e03f80f80c700000dbcfff36f07f8003e7fff3f9fffe700304f3f1c13fbe7003fffc7ffffc4f8003e73c72f9cc4e0003e33c72f8cc4e0003e03c00f80c400
  | 0, 3 => 0x18000c0600018000000000000000000000000000038070000000000000000000000000000000000000000000000000000000000000000003fffffffffc7f8
  | 0, 4 => 0x18c000063000000018c000063380700018c000063000000018c000063000000018038c0603b180000003800003b070000003800003b0000018000c060381f
  | 0, 5 => 0x33cf38dcf3fb1f000fbcf8f3ef3f1f00018c38d0633b1f00018c38d063001800018c38d063000000018c3800633b0000018c000063380700018c00c0630018
  | 0, 6 => 0xc3000030c0000000c00c703003ce0000c00c003003c07000c00c003003c0000000007000038e700000007000000e0000000000000380000000007000000e0
  | 0, 7 => 0xc30c7230c0000000c30c7230c0000000c30c720000000000c30c0030c3c00000c3007030c00e0000c3000030c0000000c3000030c3807000c300000000000
  | 0, 8 => 0x18c3fd06300f800018c3fd06300e000018c07c06300f800018007c06000f8003e73c72f9cfce7000e3cff338f3fe7000c30c7230c3ce7000c30c7230c0000
  | 0, 9 => 0x3003070c00c0e000318300cc60c018003003000c00c000000dbcfff36f3fff000d8cf8d3633f1f000c00f803003f00000db0c7e36c3cff00018c3fd0633bff
  | 0, 10 => 0x31c307cc70c0f8003ff3c7effcc4f80033cf3fdcf3c3f8003203380c80c3000031c307cc70c0f80031c3000c70c0000031c0070c7000e00031c000cc700018
  | 0, 11 => 0x31cf3fdc73fbff0031cc070c7338e70031c33fcc70fbff0030033f0c00fbe700318f38dc63fb1f003003380c00fb000031c307cc70f8ff0031c307cc70c0f8
  | 0, 12 => 0x3e3ff83f8fff07003e03f80f80ff00003e03000f80c000003e00380f803b00003e00000f800000003df3c7ef7cfcff003df3c7ec70c0f8003df3c00f7cfc00
  | 0, 13 => 0x3e33f80f8cff00003e30000f8c0000003e03ff0f80ffe7003f8ff8dfe3ff1f003f83f8cfe0ff18003e03f80f80ff07003e73ff2f9cffe0003fcff8dff3ff18
  | 0, 14 => 0x3fffc72fffc4e0003fffc00fffc400003fff38dfffc318003ffcf83fff3f07003ffc000fff0000003fc3ffcff0fff8003e33ff2f8cffe7003e33f80f8cff07
  | 0, 15 => 0x3ffc070fff00e0003ffc38dfff3b1f003ffc380fff3b00003ffc00cfff0018003ffc000fff0000003ffc000fff3807003ffc000fff0000003ffc000fff0000
  | 1, 0 => 0x3ffffff0000000003ffff80fffff00003fffc72ffffce7003fff07cfffc0f8003fff00cfffc018003fff000fffc000003ffcc72fff3ce7003ffcc00fff3c00
  | 1, 1 => 0x3fffffffffc000003fffffffff0018003fffffffff0000003fffffffff0000003ffffffc70c0f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x61c68318732060000f405703d00af000003dbf000ed7d000003dbf000ed7d000003dbf000ed7d000002ca3000a4440000028200008440000000497000202d
  | 0, 1 => 0x2862860a1884c0002862860a1884c000171d78b5c7731600151558b54571160013093084c243100013093084c2431000061c683187320600061c6831873206
  | 0, 2 => 0x3b0bb28ec2c750003b6bb68edac7d0002e7eee3b9fb6c6002e7eee3b9fb6c6002862860a1884c0002862860a1884c0002862860a1884c0002802820a008440
  | 0, 3 => 0x118111c460493900118111c4604939000494497125382f00049449712530060004944970002004000494014125182b0000800140200829003b6bb68edac7d0
  | 0, 4 => 0x179d3085e75b1200179c6975e73a2f00179c2145e71a2b00179c2005e7120200178979c5e27b3900179d79f5e77b3f0017097885c27b1000159559f565793f
  | 0, 5 => 0x179d79f5e77b3f00179d79f5e77b3f00179d79f5e77b3f00179d79f5e77b3f00179d79f5e7320600179d7885e77b1200179d79f5e77b3f00179d31c5e75b3b
  | 0, 6 => 0x2cf4054b3d18ab002ce2cf4b38bce9002c96cb7b25bc6f002c02ca0b00bc40002cf6cf7b3dbcef002cf6cf7a38aced002c02ca0b00bc400028e2874a388ce9
  | 0, 7 => 0x2cf6cf7b3d38af002cf6cf7b3d3086002cf6cf70002004002cf6ce0b3dbcc2002cf6874b3d9ceb002cf6860b3d9cc2002cf44d7b3d38af002cf44d70002004
  | 0, 8 => 0x3fffffffffffff003fffffffffbeef003fffb7cfffdffb0039e397ce78cdf9002cf6cf7b3dbcef002efeef7bbfbeef002cf6cf7b3dbcef002cf6cf7b3dbcc6
  | 0, 9 => 0x39e397ce78cdf900398393ce60cd79003903928e40cd50003fffffffffffff003f9ffbffe7ff7f003f0bfa8fc2ff50003df7dfff7dfdff003fffffffffffff
  | 0, 10 => 0x3df7dffe78edfd0039e397ce78cdf9003bebb7cefacff9003b0bb28ec2cf500039e397ce78cdf90039e3968e78cdd00039e2874e788ce90039e115ce7849b9
  | 0, 11 => 0x3fffffffffffff003ffeef7fffbeef003fffffffffffff003fffffffffffff003f9ffbffe7ff7f003f0bfa8fc2ff50003df7dfff7dfdff003df7dfff7dfdff
  | 0, 12 => 0x3f1ffabfc7ff56003f0bfa8fc2ff50003f0bb28fc2df50003f09788fc27b10003f09308fc25b10003df7dfff7dfdff003df7dffe78edfd003df7de8f7dfdd2
  | 0, 13 => 0x3fffffcffffffb003ffd35cfff5bbb003fffffffffffff003f9ffbffe7ff7f003f8bfbcfe2ff79003f9ffbffe7ff7f003f6bfe8fdaffd0003f0bfa8fc2ff50
  | 0, 14 => 0x3ffea60fff96c2003ffea60fff96c2003ffd348fff5392003ffc6c3fff3286003ffc240fff1282003febffcffafff9003fffffffffffff003fffffffffffff
  | 0, 15 => 0x3ffea74fff9eeb003ffd7dffff7bbf003ffd7c8fff7b92003ffd35cfff5bbb003ffd35cfff5bbb003ffc6d7fff3aaf003ffc6d7fff3286003ffc254fff1aab
  | 1, 0 => 0x3ffffff0002004003ffffe8fffffd2003fffffffffffff003fffb7cfffdffb003fffb7cfffdffb003fffb68fffdfd2003ffeef7fffbeef003ffeee0fffbec2
  | 1, 1 => 0x3fffffffffffd6003fffffffff7bbf003fffffffff3aaf003fffffffff3286003ffffffe78edfd
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 141 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wireD_ok_all_128 : ∀ i, 128 ≤ i → i < 141 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 13 128 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 141 → wireDOK i = true := (range_split (range_split (range_split wireD_ok_all_0 wireD_ok_all_16) (range_split wireD_ok_all_32 wireD_ok_all_48)) (range_split (range_split wireD_ok_all_64 wireD_ok_all_80) (range_split wireD_ok_all_96 (range_split wireD_ok_all_112 wireD_ok_all_128))))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 141 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 141 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | 5 => 55
  | 6 => 615
  | 7 => 683
  | 8 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe3144f3a9063cbc3771b427750ae2318
  | 5, 0 => 0xff9491b8fc3d3794f8646488efea4cfbefe5062eef45954de9d10088dba846add69c7ce2d3424587cdc34313ccd7dc05bc156d69b8c546d3b40a8ec9afc7192fa96f1649a641dae79f7cbd879e557da39e072e1b96518fc1931b7a5f87a6c51885ad99fd80f18a397f12972979367003790f9e28775e73746acd485069904ec962e093cb6184299958d2eabb508705bd4e0c4ca0429589a53c35cc373a42ce3d3591b1e632e69d5e26b156e520674ec7202f57f31d0fe5cf191ec2910b75ca4a0a839a020a23a151097ce63e095718ad038cc24e0385b4f60298b7fb
  | 6, 0 => 0x1af7fe711af080381a0fd8341a00311a199881841932068f18ce2c76187627b3185ae160184ec8a01846813e1841966d17e5a7ad17c084f517b900e117a7105d1763a33b170d28fa170095b5146dd678135dacf01338b666126c23b31212edd91184e4d21149f22210fafe6d10d6ef0210d22585108dfb000fb57c4d0f892d350ea563de0e7ab3440d8687440d15d59f0c26e5a30c12d1f90bac83940a839a020a762c270a43775b099ff3b1097f42550892ea83082a1dbb07957a0806c6272f06b6b95906a5dad80626d8910573298d0567fa510518d5c50472e2a8046cf47e0438fa7d0402104d027b432e022760e6016dcd98008ee2c40084b00c007eb388
  | 6, 1 => 0x348eb05a33f5467333eeb11b3376f89932e29cf83268995b32008a2931cf9c5931747fcf314fc4ae3092400b302a880b2ff00c9c2fef0ce12fdad49c2ee197fb2eb2619a2e7596672e70df342dee4d682dc6d7902d7eac952c42fb072bee3d5e2aaf4fd82a8e79e42a410c032a0377f129c2baac29b63fdf28d62a62285367de2808d69927bf8f0327a2b1ad274a53c72709954426c3d494264b3a102620b9262608b5c725720095249eb2a42457de7a241418ae23582dc022abcb44225a76ca21d6d258219084bb20c5df9820a99be12090380e2039fdd7201ddecc1f4d462b1eef54901ec054711d0f04c81c3932451be597ef1bba40231b4bbe1f1b061d44
  | 6, 2 => 0x4f5a6fd74ef1dd984ed591294e967e4e4e94fe3a4e944b3c4e8225634e4076434df76faa4df00e084d6517fc4c3d8b974c3ac3c24be7f4694b92cec84af0b99a4a974fec4a19e0d64a0e520d499b52454926b51048bfad1f47b6c76947ac8bfa47989971476239784698bcb645cd2be0458feefb453591d244e3171543df8d0243d5dff243ce667f433fa33f4285e06241da85e5417d6d62417ae7e74103154f3fa021c53f4b285f3eebff8f3e8136503e51fe3b3e26d9273d9603653d0e653e3c904c443b7a7d2d3b2981183acea54639f45ca439a6d15b3980deed396b594f394fcac639473ca0389b1644388010063628707535f050a635389f9734d65942
  | 6, 3 => 0x6a2f9d6769bdac7169a4938f69904ec9697828dc6907c708687c0e7167e16b2f676bb23d67238104670627f3669265f6664ccf85660e30676606f81565ff6a2e65cf15c66539ae466452eb0d6415575463877279632c349262c7ad3b629cf65d6232122c6226436761a7f2f1605cf992601061905fae7b465f734c1e5f3c4a0f5f3c2bca5f16df6a5ef83f6a5ef5b1065e71f8f65df3c6e45df32cf65d08b8ec5d03b9ec5cf3f3cf5c8e153c5c47f1045b27aa8e5a86b4fa5a85e4375a5957c459cc583a59716586592a4abf574515d656b21c8455af346c557f5c9154d7e45d544174af538beeb75316942a52b8179652862178505159a950337b984fca3cf5
  | 6, 4 => 0x84aaecad845c63d2844b56f7840206a98327622b82f7a9aa82e41c9182cf70fa8277192481dc083d81db8c7a8149bd028103242c80a4e2c77fe457a97fcf8a267fa1e4517e6b005c7de26d157d58b3167ce3df407cb3fb687cacc80e7c91203a7c2a65757beb5b9d7ae56f737a1a3cad797ec6d1792cb17478bc514e789ffcfc784a37a477c76e4b76e41f8576cc466276c49c257693aa32766dc7b074bcc57d74289a0073ccaf6873a727dd7302702f7241060971a8d4f071a152de706fc19e701c3985701370f86ffc5cde6f68b0726e5220c56e1aba406df384186d5d4dc16d5716db6c5b8f3a6c24c4ee6ba2e3c56b6f08336af704b56ac1261e6a962b24
  | 6, 5 => 0x9f6861d19f67cab99f25690c9efdaaf79ea165819e9660029e2954c09dccd3d09d47d3639b5bb1f19b5a8a139b27740c9aa6da719a0181f1998bcfd1996e8882988d0e039839f57d9811f11d97ef880397a338ae96c57ec89544b70b9486a72a93f7dde9939a8882934f2dc4934b8bf09309a0c392f9ae429200fbc2920028c091d7069f919a85489129b39190fb286990f92fdc90ccfe88904717af8f6a7ab58f40cfbb8d7f28bd8d7ea7078ce6acb38ca1c75b8babd6758b9d9a838b9167418b34a47b8b3305c98a2b1c6489e6106889cec5d189bd2e71895dfe5687f329e7879169e88786dcb9878389bf86329150862e22fd8614974685d1b7bf84f9390c
  | 6, 6 => 0xbce92dbfbce537febce0ee17bbdddb3ebbd5d798bbca2fcdbb9554cdbb02fa31ba754431ba26d3d4b93e8312b9244151b8835ffeb8750d6ab853a286b791368db749d50ab68b64efb62fce1db5ed3c51b5b4c94fb369e4f5b19c21f6b194ccd3b17ce537b104e2a9b03b1c5fb0167aacb0084028b0041179afe6968bafa76697aef48215aecee7e4aeb1faadae651889ae0f150dadce3011ac637b96ac3bcc57ac142108ab1f6bdaaa7c5c56a9629ffba8bab558a898adeca8255610a7b0e629a7454648a744aa91a6bf7766a68276e6a6768364a5ba2e26a4bc745ba454eee0a406231da2dee76ea2c26954a24d3e86a204a732a09a887ca059fd589fd89fc8
  | 6, 7 => 0xd54af029d51552b6d4f23805d499d050d43a869fd2906430d277150ad25267c8d1f8e2cbd1ddd35fd1d46c3dd1d09159d0cfa936d02ede41cfba4a1ccfa9f353cf6ae6fbcf5420d8cec6fd4acec12179cea355f7ce6a62a9cd4223a3cc98182ccc68b3bfcc54468ccc3dbb03cc2e1990cc0866cecbe3e4b8ca77f1c2ca4e82bbca011952c8bf4a13c8b74ff0c89b3aa8c85246a6c840f805c80b3e80c7e9128dc75cace6c711fdfbc6fa342cc6478a4cc63d3690c5c5fd30c576664ec52d6e65c49e2c96c4596798c4359a57c3d4b099c372a021c3248b03c23da4f7c1c536dbc1438dfbc1056404c073f7a0c0079a52bfdda1e4bf907b7bbe3bf042bcf879d7
  | 6, 8 => 0xf3099edff27b317ef1dfc445f0c1c55bf0b61a27ef12d323ee73db6eee138399ee0b492fedf3b601ed8df463ed0f2146ec9aa4e8ec6f887bec41d777ebed4b1aeb1d37caeb1a9bc8ea74fab3e9c4d5cfe99a86a9e93b0ce9e82d86d0e7b0b62fe6352adae61ed41ee5f1b306e5de7765e5b38b9ee5b37e5de59ac286e5535629e54f2f0ae542f83be4b17f39e3fa934ee3aa1307e39c52d4e2f79b26e2590ed6e1fdc4b7e1d78511e1cb28dee17cf3aae0ddeeb7e0b0c46fdf66fd53ddbfcb30dd580b4fdcf7b9f8dc7f4948dc240b61dbebff0fdb4326edd9084f52d8ec8c0ad83420ded8078597d757804fd6d45f23d66d61e3d6683848d5ba5b61d57a8d8c
  | 6, 9 => 0xffed0bd4ffdd78bdff2ee50efefdf7f2fec7e6ddfec4a47ffe5e55f8fe3327c1fdd8b0defdaefc54fd82f821fccebbc2fcc1f12efcbc311efcae0856fc59569ffc197b52fc02cecffbaa1b15facfb439fab47fa8fa8eaa6ff96ffaddf955a2faf941b908f93770f2f8d4c65cf760f6a9f6815d28f62b4b74f61649e1f6045146f59f4fabf5424769f524d273f4c177d5f3c7c120f349d219f3487b4d
  | 7, 0 => 0x1983ef5b196926bf1917953718ed5c0818b98c20189246be1867ad14184d71d4178028051773f91516ff67ae16ed244d169ad4dc167ebc1d1658ec5614f312d414c25be7147387c8141f8fdd140ddc32133606d9132f5a0212fd05a512c7ac7e126f593f11f546a6111d5c6110bcd6ce0f970d4b0f88aeee0edcd7070ed48efb0e532e160e50224f0db6ae630db3a33c0d4c5b2b0d2c2e290cda57470c56f7340c041eab0bedd9ed0b8bbf6b0a5133e10a4a180909d69a71097037230801277907852a5a06d33f7405c078cc058c8cb80544cdf60499b2c10451cc9a0402104d03a5f4b30346c6ec02b51b8801c0cf2f0185e19d01737d8800f8abef002f4827
  | 7, 1 => 0x30b17a1b30a9414830452eee30187380300d39e92ffd69612ee5f83b2ea7d59d2d6782ad2d2b64b72ceb381e2c9d909e2ad2a9b42aa950482a339e29292e66d928f2496d28a5bcb426c74c0626b609292547379b25029ba324c639ab24c4815c24bad1af24923197241a19e7237a559e2358f6eb2315feea22f2b3902222d264220a9a9b21d460ea216845b42136416c212bd532201138cd1f505e561f28e87e1ed943511eb180c41df0a8231dbf2e791da3c2791da0f8bb1d7d6fd81d22f2e51d0c61251cdca4e31cc9b3b41c91f0b51c7f660e1c3bd1d81b9b06e31b92f38f1b6588df1b54b30e1a51558f1a4426601a2efa0819e4b47719c2d80519b22bfc
  | 7, 2 => 0x470ecdb246f3f1d646e757da4621c469455fb1d04541e848452bb7f64514c0b444aae8624488eff64323f83b4307780a42a809fe414c63494133469f412582f040fd5c8940b9cff8408d44063ff1a89f3f643da43f521ef63eca17bc3eb72f933eb5e2393e518b853e0800243da3a9703da141243d9f9c853d7b1e3a3d41059b3d32d0403d0bb5b13d084ce73d0508da3ce83b323ca49d893c79d3023c5cd0913c394efb3c153f903bcc4b8e3a9cdd1a3a2919be3a1aa6c238b8fc73386dc6753818317e380b1a5e37a8b67b375c328c36ce802a35db239335a833393578c84e356a86a334bd92e333e83ed833ac494931c32ec331b30d7c315f0dca3116eaad
  | 7, 3 => 0x5eec2d245ebd6c475db7a25f5d3edab75c6ed33a5bcd8fcd5b8a9b545b7badac5b1760205ab5abb15a9a33625a910ab55a24f22f5a0f56b159bf3e1359af2fc258bcfd2358871ddb56cff38d56713ef95656782a564fc878564cc3ef562852a05619d07f55fdc57d55e7a0d653e9ff785391b86c538ed0be533d435d5310cae852e1023b52c780f052b23514526f455b52652dd55264f30152377d0751bbbb7551529dc450c1bb7d50ba5f8b509f8ca3509cfade506e3a1a50429db54d2f3c8a4c8364a34c50a0f34c1021324c02950f4b43cfa04b36c4a04b0d46544a258bc54a1cb69d49dfd61948a30f4847e5621747c656fb47aec13b477294e64749554c
  | 7, 4 => 0x71801e44711403f870f150466f9675c96f36b6b86f1f7e7a6ee55b736ebd78496e160c566d7b8cdc6cd46e566cbbbdf06c96dad26bf88c416bf2d3266bd02c766bbf6b7e6afb3f026af4746f6aeac5db6ad542766a20792e6a04d46d69904ec969415288690b0d39688b91116874221a686021f6685bd80f68273a5d67e36ec267af13ba679e3ab8679b211f6716b47367108e5267103ec56608c413655e0be164bb1a686438425e6430b85d63ff7f4763d8096f63716914630363cc62a89ff7628eab4b62125aeb620d6f8d61ede05661b0ce8d619f6a45618d5a7e6167758560a42f0260965ffb608a602b604bbc7e6014a9d05faaa4325f6ce3e65f40357b
  | 7, 5 => 0x8f95124e8ec5c3078ea1b5b78e6a85208e3118c78dfd48df8d8425078cac4f718b1d15ca8a7a9a9d895198f18911bc2488c8f86087abe572868acfaf8644821285db428985cf5b43859d96c6855c72848507f4ca84689b4d84013fe783490ab082fc963682adecd8824f20f6824ebd7681f06d1281a2fbbd8130b34b8128f3f3811277058077f719804dee4d7dc3c7c37db0481d7d55c27b7cc8e7197c3a52057b7c8fb07ae964887ac3e1087a98c0657a7938dc79ff8fe979fc07f67985c097773a3b4c770282c076abcfae768e63657651891876374ac775a337077547f2db74e1c74f749f06a7742c1b037414985b739f2b3972c1bc447278be20719204c5
  | 7, 6 => 0xa6ea9da8a69e95f1a5dd0329a54e664ba54349f0a5157678a42a80b8a3dc3944a3bebdf8a3ac4ce7a304b735a1f4e361a039bc45a022680c9f9b20929f57d0349f36c9de9f33e81a9ec6680a9eb318869df24a1a9deb9d439de979739dc6e8679d717a869ce2885c9bea8a5f9bca85189b67b39d9a02cdee99f9d8c3999e3acc98fd6fd798e639c898d247e098c8770b989ed467988b180e97e4107297de4ccf97b3be83979476b897941ecf9790a9e097181da996f519d9966e67f0964fc4fc95d47bb295546bd094ffe11f94dbd1b494acc9529492ddb293a06ffc935864a69353153f923c767591ffdd07913e368f911bcb6190dec3a28fe353b78f9730f6
  | 7, 7 => 0xc02126d4bead66f1be769f18be620e8cbd95ab3dbd541193bd4e9e51bd15572dbbaec883bb5f66ffbab4727aba6f74b5ba322c81ba2b822db9fc0058b9eea521b9c192a0b9a45e1db96ac126b95ca379b8db3bf4b806c79fb7f96484b7d2f7b7b7794bf6b6e02c80b5f481dbb5e0fc76b535655eb4659c05b40dd47bb35ff266b32747c9b2c52d47b275c1e6b1838f47b158ad0fb14a7c74b110084db0bd8805b0316723b0049811aff87daeafe37ca7af0a244eae9fb3e9ae08364cadf62d26ad1f9a1cac584a90aba7945fab8e1314ab1ee052aabb0592aa7319c3aa6baa8ba96bd003a92e1f67a8aceb64a888922ba7de7870a77db8c7a768b603a70cc526
  | 7, 8 => 0xd916e5cfd7fdd228d7b87841d676da41d65b2656d5f72ec6d58f793dd519e096d5053b33d4f48f2ad4b5a9d7d4a0f089d45050ead4034cd6d3d6fe7ad35f5289d358ca24d2c7c583d118e234d0c9d227d0657b73cff609b7cee4c42bcedaf033cea8ef3bce16f6e3ce00b9e2cd9702facccd458fcbd6d1cbcbbcb7cecb884e68cb694c08caccec61ca2c216cc972257ac93ee6dcc90dcec6c8e27018c82a4e78c7fd48dcc7bf284bc7abb727c77e7691c77d5d96c6dc9e7ac66c1ee5c6579413c613a061c5825014c5742e9cc4cca2acc3e57ed0c3cb5e91c3827a75c3753fb4c353e105c2d474bfc2157f87c18ac36bc11b76cfc0edcc81c0510313c026c9e4
  | 7, 9 => 0xefb5a3deeeca28f2ee9b0dd6ee82c328ee18b783ed6973f8ed070007ed03ec8bece046c1ec85e6b5ec663512ec4ae460ebf3dd49ebeba476ebc5bbfbeb7d2b56eb406b8feb1c83beeace13c6eaac3b0bea36d74aea26b1ebe9b88a37e9a9cac8e9877a69e836ca65e7baf5ffe78c552be7311744e72b167be7125d9fe62388c3e604fcffe5685c65e50d18f3e47a7377e445238de3cc9162e3c453f9e3963e6de3412cc1e2760958e2182b15e042b81de010dfbadffd34dddf1b03fddf0b1436de9c7c68de7c5035dde38353ddb2f137ddae2572dccedae9dc851221dc5b1b28db7c6105db747efcdae5b725dab6ff36da8a437ada5e734eda025fd3d982c8fb
  | 7, 10 => 0xff652815ff33d146fee73185feceb7ccfe09dc14fddc089cfd373359fc4e4806fba0a51cfb6d2ecffb3c38d9fb23d5c7fabb6945fab21684faa3a2ccfa359d84f9dd0963f9a8b337f98cef47f8efc2edf8037aa5f7f3cd67f7d668baf7af6be0f77c0b91f6b22f67f6b00b97f63e7977f542c7dcf46969daf3498f0ef303e5cdf303c3f4f2f404dcf2dc4118f29f8f19f29bf981f26d989ff24622c7f1af9c79f13196a3f05ab396efdc7d24
  | 8, 0 => 0xfe971ab2f9554771f56a71faee12c54de5f2c308c708d5a6c43bc065bc1d1430b40748eea0e187958ff96af68d2c30e469904ec96356820c5d017f514e31041e481af57146d95771358f846f1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x53484201000004348420000000534842010000043484200
  | 5, 0 => 0xc910800000000c9105000000000000600000000c410300000000c9105000000008410000000000c910800000000000060000000000004000000000000500000000401030000000000005000000000000800000000c9105000005348420100000000c910100000500c520400000544c820700000000c81020000000000006000005344020400000000c910500000500c520200000500c5204000000008410100000500c52020000000000003000005204120200000000841030000032084202000005344020200000500c5202
  | 5, 1 => 0x53440204000000004010300000544c820700000000841030000043484200000000008410a00000000c41030000000040103000005348420100000000c910800000000c8102000005444020400000000c9109000000008410000000000c910500000544c820700000000c910500000000c9105000000008410100000000c9101000000008410300000000000060000000000005
  | 6, 0 => 0x90000054440207000000000000300000000000040000000000005000000000000700000000401020000000000005000000001210700000544c820400000520c520200000008122040000010440204000000000000900000500c520400000000c4102000000000a1020000000000007000005110d204000000000210200000000000060000054480204000005310920400000544c82040000020480204000005310920400000000000010000020480207000005344020200000210802040000000000009000000180a207
  | 6, 1 => 0x500c5202000000000e10700000000c8102000005304120400000000000060000000000004000005448020400000000401020000000002102000000000000400000314c8207000000000a107000000080620700000544c820400000000000050000032084207000005308120400000500c5207000000000e107000000000000900000544c420700000510c12040000000000003000000180a204000000000610700000304c020400000000021070000000812207000005210d204000000080620400000500c52040000052041204
  | 6, 2 => 0x544c8204000000000a102000000080a2070000053109207000000000000100000504c4204000005448020700000000c810200000531092040000053504204000000004010300000000401020000051101207000000000210400000544c8204000000180e2070000000000006000000181220400000000c8107000000000000500000000000050000053041204000000000000100000000c910500000000000050000000000004000000000000300000544402040000000000005000000180a204000000381220700000544c4204
  | 6, 3 => 0x5210d2070000000000005000000180e20400000520c5204000003208420400000104402040000000002102000000000000400000501092070000000806204000000008010700000000c410200000544402040000020480207000000000000500000000121070000000000004000000000a107000000000210400000000c810200000000c9109000000080a2040000000000006000003208420200000000000030000000000005000000081220400000544c8207000005110d204000005444020400000000000010000000002107
  | 6, 4 => 0x5304120400000000c810200000304c0204000005310920400000000000030000000002104000000000000500000000061040000000000009000000280e2070000000000004000000281220400000000021040000000012104000000180e20400000510c120400000324c8207000000000000500000314c820400000520c5207000000001210400000000000010000000000004000000000a107000000000000100000500c5202000000000000300000000000020000000000003000000000610700000324c8204000000080a207
  | 6, 5 => 0x80e204000005344020400000304c0207000000000000400000000c4104000000000000700000304c0202000000080a20400000000c410200000544c820400000000c910100000000c8102000002148420700000510812070000000000003000000181220700000304c020700000214842040000000000004000000000e10200000000061020000053109204000000004010400000510812070000000002102000000000610700000520412020000000000006000000180a204000000000610400000214842040000000000007
  | 6, 6 => 0x501092070000000000001000000001210400000000000070000000000009000000000a10400000000c810700000520c520200000000121070000000000007000000000610400000314c42020000000000009000000280e204000000000000100000000c91050000000006107000000004010200000000021020000052101207000000080e207000000000000300000000121040000020480207000000000000400000544402040000021040207000000004010200000000c4102000000000e1070000053440207000005210d204
  | 6, 7 => 0x5350420400000500c5207000000000000300000000000040000010440202000001044020700000500c52040000002812207000000180e204000005108120400000314c42070000000000001000000000210400000544c42070000000006104000005448020400000500c52020000000006102000000000a107000000000000100000008122070000000002107000000000000900000000000030000000000003000000000a1040000053440202000000381220400000500c520400000314c420400000324c82040000000002107
  | 6, 8 => 0x530812040000052041207000000000a102000000010d1070000051101207000000008410300000314c8207000000000e107000005250020400000544c420400000000c9109000004350920700000000c81020000053440204000000000000b0000052041204000000080e2040000020480204000000000000300000544802040000021040204000005344020700000000000010000051081204000005448020700000531092040000000040102000000000a107000005344020400000314c820700000000811010000000806207
  | 6, 9 => 0x5000000280e2040000000000001000000000e1040000000000002000000000a1040000000012107000000000000400000018122040000000000005000000000000500000544c4204000000000a10700000000000030000000000005000000000e1040000053081207000000000610200000000000030000000000003000000000000400000544c8207000003004020400000000c5102000000080620400000000c410200000530412020000000000009000000000a1040000000000002000005048420700000000c5104
  | 6, 10 => 0x210200000544c8204000000000000100000000c81020000051081204000000000000300000544c820700000000c810200000324c820700000520c5207000000000e10700000000061020000000040102000000000000500000511012070000053041202000000000610200000500c5204000005444020700000500c5204000000181220700000038122070000000000005000000000e1020000000000004000000080a20700000544c420400000314c820400000000c01040000000000003000000080620400000500c5204
  | 6, 11 => 0x50000002812204000000000000300000000000040000000000005000000000000400000544c8204000000000000300000304c0207000000000a102000000000e1040000020480207000001044020700000520412020000002812207000000000000500000000021070000051101204000005344020200000544c82040000043509204000005310920400000534402040000000000006000005048420400000304c02040000010440204000000000000500000214842070000000000005000005110d2070000051101204
  | 6, 12 => 0x520c520400000500c5204000000000000100000000000030000000000005000000180a20700000000000050000000000005000005304120700000544c420400000324c8204000000080e20700000520c52040000000812204000000000a10200000000000090000000000005000000000000500000028122070000030040204000000180a20400000000c8102000005304120400000520c1207000000000e102000000000e107000000080a20400000000000030000000000005000000180a20700000000121040000000000003
  | 6, 13 => 0x200000000000010000010440202000005204120400000511012040000054440207000001044020700000544c820400000000061040000021484204000000000a107000005110120700000304c020400000314c42040000000000006000000004010200000000061040000000000001000000000000700000000021040000000000007000000000000900000500c5202000000000000300000544c820400000000c41020000000012104000000000000300000314c8204000000000000500000000000020000000806204
  | 6, 14 => 0xe102000000000e10700000000000070000003812207000000180e20400000000000060000000002104000000000a102000000000000500000000000040000000000003000000000000500000544402070000000000005000000000000100000314c4207000000080e204000000000a104000005344020400000000c410400000544402040000000000009000000004010200000544c82040000003812204000000000000300000000000060000054480207000000000000500000520c1204000000000a1070000000002107
  | 6, 15 => 0x6104000000001210700000314c42040000053109207000000000a10400000520c5204000000004010400000530812070000000812207000000000000600000501052040000000000005000000000000200000000021020000000000007000000180e207000000000000100000000c410200000210402070000000000007000000000000500000000021070000053109204000000080a20400000000000040000053440202000000000210400000544802040000000000005000005344020700000520412070000000000006
  | 6, 16 => 0x3000000280e204000005110d20700000520c5204000001044020400000000c810200000544c820700000304c0204000000000000700000000021040000000000006000005448020400000434c02070000000000001000000280e20700000500c5204000000000000500000000000020000001812207000000000610700000000000050000054480204000000000000200000000000010000000006107000000000000900000500c5207000000000000300000000000070000000040102000000000210700000544c8204
  | 6, 17 => 0x4250120700000000401020000051081204000000000210700000544c8204000000000a102000000080e20400000018122040000053440204000000000210400000530812040000000002104000000280e207000000000000700000000021020000052041204000000000000500000000021070000000000006000000000e102000000000a1070000000000003000000000000500000000c9101000000000e104000005204020400000000c910500000500c52020000000000003000005204120400000000000050000021080207
  | 6, 18 => 0x544c820400000510c120200000000000090000053440207000000000000500000504c8204000005010d2040000000000001000000000000300000434c0204000000000000100000501052040000020480204000005344020200000000c410200000028122070000051109207000000000e104000005108120700000000c8102000000000000600000000061040000053440204000000000e104000000000000500000000000060000000000003000000000a10700000000c9109000005308120400000000401040000000040104
  | 6, 19 => 0x5110d20400000000000070000000000009000000008410100000314c42040000053041207000000010d107
  | 7, 0 => 0x500000000c510400000000000050000000012104000000000000c000000008110400000000021040000000000005000000000e1020000000081104000000000a10400000000021040000000000004000000000610400000000c1102000000000000100000000c0104000000000000200000000021040000000000005000000000000500000000061040000000000005000000000000300000000c910700000000c4104000000010110700000000061040000000000005000000010110400000000000070000000006104
  | 7, 1 => 0x9000000000210400000000c810400000000c110400000000801040000000000002000000000000b000000000000400000000000020000000002104000000000000b00000000000090000000000009000000001210400000000000070000000041102000000000610400000000000020000000000001000000008110400000000c41040000000002104000000000000100000000c01020000000006104000000000610200000000c510200000000061020000000006102000000000000300000000c01070000000000004
  | 7, 2 => 0x10000000040104000000000000900000000c8102000000000000300000000801070000000081102000000000000d0000000000003000000000a1040000000101104000000000000200000000000030000000109104000000010510700000000000090000000000009000000000210700000000851040000000040104000000000e10200000001051040000000002104000000000a107000000008110700000000c4102000000000a104000000000000100000000c110700000000000010000000000009000000000e104
  | 7, 3 => 0x20000000000005000000008110400000000000050000000000003000000010d107000000000a1020000000006104000000000e10400000000000050000000000005000000001210400000000000090000000002104000000000000c00000000000090000000000001000000010d104000000000a1040000000000004000000000000500000001091040000000000005000000000000400000000000030000000081104000000000e10400000000841070000000000002000000004010700000000021040000000080104
  | 7, 4 => 0xe10700000000c4104000000000a1040000000002104000000000000d00000000000010000000081102000000000210400000000000070000000012107000000000610400000000000040000000000009000000000000d0000000105104000000000000100000000021040000000000001000000000a1020000000000002000000000a104000000000e1040000000002102000000000000200000000c11040000000012104000000000000200000000061040000000002104000000000a104000000000000600000000c0102
  | 7, 5 => 0x610200000000000010000000000001000000004110700000000c5102000000001210400000000c41040000000101107000000010910400000000000090000000006107000000000000d0000000000009000000000000600000000061070000000080102000000000a1040000000000005000000000e1040000000006104000000000000c000000008110400000000411040000000000009000000008410400000000401040000000000001000000000000100000000000010000000081102000000000000200000000c5104
  | 7, 6 => 0xa1070000000006104000000000000500000000c1104000000000a10400000000c8107000000000000200000000000030000000000003000000000e10200000000021040000000000005000000000a10400000000c41020000000000004000000000000300000000c4107000000000610400000000000040000000109107000000000000d000000000000900000000c8104000000000000c00000000000030000000000005000000000e10400000000000030000000101104000000000000500000000000090000000006104
  | 7, 7 => 0xc81040000000000002000000000000500000000000020000000006104000000010d1040000000081104000000010110400000000000050000000000002000000000000900000000021020000000000002000000000000500000001051040000000000004000000000a10400000000000020000000000001000000000000900000000c910700000000c810200000000c41020000000000009000000000610400000000121040000000002104000000010d1040000000000007000000000e10400000000061020000000000003
  | 7, 8 => 0xb0000000000001000000000000400000000c51040000000006104000000004110700000000000030000000006102000000000210200000000061020000000000002000000000a1020000000000009000000000a102000000000000d00000000061040000000105104000000000000300000000c110200000000021040000000000002000000000000c00000000c01070000000000003000000000a104000000000000c000000000000400000000c0104000000000a1070000000000004000000000e10200000000c1104
  | 7, 9 => 0x8010400000000000040000000000001000000000000b00000000c51040000000041104000000000000100000000c4102000000008110700000000000010000000081104000000000000400000000000030000000000005000000000000600000000c510200000000000010000000000004000000004010200000000000090000000000002000000000000c00000000000050000000000004000000000a1040000000000005000000008410400000000000020000000000001000000004110200000000401040000000000005
  | 7, 10 => 0xd0000000000004000000000000200000000000020000000085104000000000000900000000c01040000000012104000000000000200000000801040000000000009000000000e10400000000c510200000000000050000000000002000000000000200000000000050000000000005000000000000100000000c510700000000c81040000000000005000000000210400000000c8104000000000000c00000000c81020000000081104000000000210200000000000020000000080107000000000e10400000000c9104
  | 7, 11 => 0xa1040000000012107000000000e104000000000000700000000c1104000000008010400000000121040000000000001000000000e1040000000000007000000008110400000000061020000000002104000000008110200000000000010000000006104000000000e10200000000000020000000000002000000008010200000000851070000000000002000000000a10400000000061040000000081104000000010d1070000000000006000000000a102000000000e10700000001011040000000000005000000000a102
  | 7, 12 => 0x21020000000000005000000004110700000000c51020000000000005000000000000200000000000010000000000005000000000a102000000010d104000000000e104000000004110400000000401040000000000002000000000000500000000c1102000000000610700000000000040000000085104000000001210400000000000090000000006104000000000000d0000000000009000000000000100000000000060000000000002000000000000500000000000020000000002104000000000e1070000000000001
  | 7, 13 => 0x1210400000000c0104000000000e1040000000000006000000000210700000000c8107000000000e102000000000000200000000000020000000012104000000000e1020000000000004000000000a104000000000000300000000841020000000000009000000004010200000000c41070000000040107000000010910700000000c41040000000002104000000010d104000000000000d000000010910400000000000010000000006104000000000210400000000c9104000000000000b00000000061040000000000002
  | 7, 14 => 0x81104000000000a1070000000000004000000000a104000000000e104000000000e1040000000006104000000000000300000000000020000000101107000000000610400000000801040000000000003000000000000b00000000000040000000000001000000000610400000000c5104000000000a1040000000006104000000000e10400000000061040000000000003000000000000100000000c01020000000002102000000010110400000000000050000000006102000000000000100000000061040000000000001
  | 7, 15 => 0x61040000000002104000000000000600000000000050000000000005000000000610200000000c01020000000000002000000000a1070000000000003000000000210400000000c41040000000000009000000000000100000000c810400000001091040000000000001000000000000c000000000a10400000000c8102000000000a10400000000c11040000000000005000000008010400000000000040000000006104000000008110200000000000090000000006104000000008110700000000411040000000000001
  | 7, 16 => 0xc110200000001051070000000002107000000008410400000000c51070000000040104000000000a107000000000000500000000c5104000000010d104000000000a10400000000c1107000000000210200000000811040000000000001000000000210200000000000010000000000004000000000000c0000000000003000000000000300000000000070000000000002000000010510400000001091040000000002104000000000e104000000000a1040000000000009000000004010400000000c810400000000c1104
  | 7, 17 => 0xc01040000000000003000000008510700000000851040000000105107000000000000500000000c0104000000000000b0000000000009000000000e10400000000c5107000000000e1070000000040102000000000000c0000000012104000000000e1040000000002104000000000000400000000000020000000084107000000004010700000000000010000000000005000000000a10200000000841040000000002102000000000a1040000000040102000000000a102000000008510700000000c11070000000080104
  | 7, 18 => 0x50000000002104000000000e10200000000c510400000000c4104000000000000100000001091040000000002104000000010110400000000000090000000081104000000000000c0000000000003000000000000300000000000090000000006104000000000000300000000000020000000041104000000000610200000000c01020000000000003000000000000500000000000030000000000003000000010d1040000000006104000000000e1040000000080104000000008410400000000811040000000000003
  | 7, 19 => 0x300000000000030000000006104000000000610700000000021040000000000002000000000000200000000811040000000000005000000000000900000000021020000000000005000000000000200000000000050000000000003000000000000c0000000002102000000000a10200000000000020000000000002000000008110200000000c810400000000c11020000000000002000000000e1040000000000007000000000000400000000121040000000081104000000000610400000000c4102000000000000d
  | 7, 20 => 0x300000000000020000000012104000000000a1020000000000009000000000000300000000000070000000000002000000000000500000000000060000000002107000000000a104000000000610400000000000040000000002104000000010d104000000000000c000000000000500000000000050000000000004000000008410200000000000030000000085104000000000000b00000000401020000000000002000000000610200000000000010000000080104000000000000b00000000c9104000000000e104
  | 7, 21 => 0xc0104000000000000200000000000030000000000002000000000210400000000c8104000000001210700000000c9104000000000000200000000000020000000000005
  | 8, 0 => 0x4000000000000200000000000070000000000004000000000000400000000000040000000000002000000000000400000000000040000000000004000000000000200000000000040000000000004000000000000400000000000040000000000004000000000000700000000000040000000000004000000000000400000000000020000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_205 roots_205 5 s ws hint
  | 1 => checkCutEntry dom_223 roots_223 6 s ws hint
  | 2 => checkCutEntry dom_228 roots_228 7 s ws hint
  | 3 => checkCutEntry dom_226 roots_226 6 s ws hint
  | 4 => checkCutEntry dom_231 roots_231 8 s ws hint
  | 5 => checkCutEntry dom_227 roots_227 6 s ws hint
  | 6 => checkCutEntry dom_197 roots_197 5 s ws hint
  | 7 => checkCutEntry dom_230 roots_230 8 s ws hint
  | 8 => checkCutEntry dom_215 roots_215 5 s ws hint
  | 9 => checkCutEntry dom_209 roots_209 5 s ws hint
  | 10 => checkCutEntry dom_212 roots_212 5 s ws hint
  | 11 => checkCutEntry dom_224 roots_224 5 s ws hint
  | 12 => checkCutEntry dom_221 roots_221 5 s ws hint
  | 13 => checkCutEntry dom_225 roots_225 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_232 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_205 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_223 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_228 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_226 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_231 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_227 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_197 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_230 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_215 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_209 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_212 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_224 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_221 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_225 _ hc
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
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 3 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 3 → (Z 3) i = true := z_3_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 16 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_16 : ∀ i, 16 ≤ i → i < 17 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 17 → (Z 4) i = true := (range_split z_4_0 z_4_16)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 16 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_16 : ∀ i, 16 ≤ i → i < 32 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_32 : ∀ i, 32 ≤ i → i < 48 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_48 : ∀ i, 48 ≤ i → i < 50 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 2 48 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 50 → (Z 5) i = true := (range_split (range_split z_5_0 z_5_16) (range_split z_5_32 z_5_48))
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
private theorem z_6_144 : ∀ i, 144 ≤ i → i < 158 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 14 144 = true)
private theorem z_6 : ∀ i, 0 ≤ i → i < 158 → (Z 6) i = true := (range_split (range_split (range_split z_6_0 z_6_16) (range_split z_6_32 (range_split z_6_48 z_6_64))) (range_split (range_split z_6_80 z_6_96) (range_split z_6_112 (range_split z_6_128 z_6_144))))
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
private theorem z_7 : ∀ i, 0 ≤ i → i < 240 → (Z 7) i = true := (range_split (range_split (range_split z_7_0 (range_split z_7_16 z_7_32)) (range_split (range_split z_7_48 z_7_64) (range_split z_7_80 z_7_96))) (range_split (range_split (range_split z_7_112 z_7_128) (range_split z_7_144 z_7_160)) (range_split (range_split z_7_176 z_7_192) (range_split z_7_208 z_7_224))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_8_0 : ∀ i, 0 ≤ i → i < 16 → (Z 8) i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_8_16 : ∀ i, 16 ≤ i → i < 25 → (Z 8) i = true := span_ok (by decide +kernel : span (Z 8) 9 16 = true)
private theorem z_8 : ∀ i, 0 ≤ i → i < 25 → (Z 8) i = true := (range_split z_8_0 z_8_16)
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
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 14]⟩], 15⟩
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027674969497728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
theorem hT_top : ∀ r : Fin 64, goal_232.testBit r.val = (16918027674969497728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027674969497728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (16918027674969497728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_232 10 hT_top (by unfold IsConst; decide) low_232
end PEqualNP.Outside.V_meta_77646__k10_aux
theorem PEqualNP.Outside.V_meta_77646__k10 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027674969497728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
   ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027674969497728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_77646__k10_aux.upper, PEqualNP.Outside.V_meta_77646__k10_aux.lower⟩
