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

namespace PEqualNP.Outside.V_meta_77615__k10_aux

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
def dom_81 : Nat := 0x22222222
def goal_81 : Nat := 0x22202000
def roots_81 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_85 : Nat := 0x2222222200000000
def goal_85 : Nat := 0x2220200000000000
def roots_85 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_129 : Nat := 0xaaaa
def goal_129 : Nat := 0xa880
def roots_129 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_137 : Nat := 0xcccc
def goal_137 : Nat := 0xc880
def roots_137 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_145 : Nat := 0xf0f0
def goal_145 : Nat := 0xe080
def roots_145 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]
def dom_149 : Nat := 0xf0f000000000
def goal_149 : Nat := 0xe08000000000
def roots_149 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]
def dom_153 : Nat := 0xff00
def goal_153 : Nat := 0xe800
def roots_153 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
def dom_157 : Nat := 0xff0000000000
def goal_157 : Nat := 0xe80000000000
def roots_157 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
def dom_161 : Nat := 0x2222222222222222
def goal_161 : Nat := 0x2220200022202000
def roots_161 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_165 : Nat := 0xa0a0a0a0a0a0a0a
def goal_165 : Nat := 0xa0808080a000800
def roots_165 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_173 : Nat := 0xaa00aa00aa00aa
def goal_173 : Nat := 0xa8008800a00080
def roots_173 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_185 : Nat := 0xaaaa0000aaaa
def goal_185 : Nat := 0xa8880000a880
def roots_185 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_189 : Nat := 0xcccc0000cccc
def goal_189 : Nat := 0xc8880000c880
def roots_189 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_193 : Nat := 0xf0f00000f0f0
def goal_193 : Nat := 0xe0800000e080
def roots_193 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_197 : Nat := 0xff000000ff00
def goal_197 : Nat := 0xe8000000e800
def roots_197 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
def dom_201 : Nat := 0xaaaaaaaa
def goal_201 : Nat := 0xaaa0a880
def roots_201 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_203 : Nat := 0xaaaaaaaa00000000
def goal_203 : Nat := 0xaaa8a88800000000
def roots_203 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_204 : Nat := 0x33333333
def goal_204 : Nat := 0x22202000
def roots_204 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_206 : Nat := 0x3333333300000000
def goal_206 : Nat := 0x2220200000000000
def roots_206 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_211 : Nat := 0xf0f0f0f000000000
def goal_211 : Nat := 0xe0a0e08000000000
def roots_211 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_215 : Nat := 0xff00ff0000000000
def goal_215 : Nat := 0xea00e80000000000
def roots_215 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
def dom_216 : Nat := 0xffff
def goal_216 : Nat := 0xe880
def roots_216 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_218 : Nat := 0xffff00000000
def goal_218 : Nat := 0xe88800000000
def roots_218 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_219 : Nat := 0xffff000000000000
def goal_219 : Nat := 0xeaa8000000000000
def roots_219 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_221 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_221 : Nat := 0xaaa8a888aaa0a880
def roots_221 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_222 : Nat := 0x3333333333333333
def goal_222 : Nat := 0x2220200022202000
def roots_222 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_223 : Nat := 0xcccccccccccccccc
def goal_223 : Nat := 0xc888c888c880c880
def roots_223 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_224 : Nat := 0xf0f0f0f0f0f0f0f
def goal_224 : Nat := 0xa0808080a000800
def roots_224 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_225 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_225 : Nat := 0xe0a0e080e0a0e080
def roots_225 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_226 : Nat := 0xff00ff00ff00ff
def goal_226 : Nat := 0xa8008800a00080
def roots_226 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_227 : Nat := 0xff00ff00ff00ff00
def goal_227 : Nat := 0xea00e800ea00e800
def roots_227 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_228 : Nat := 0xffff0000ffff
def goal_228 : Nat := 0xe8880000e880
def roots_228 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_229 : Nat := 0xffff0000ffff0000
def goal_229 : Nat := 0xeaa80000eaa00000
def roots_229 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_230 : Nat := 0xffffffff
def goal_230 : Nat := 0xeaa0e880
def roots_230 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_231 : Nat := 0xffffffff00000000
def goal_231 : Nat := 0xeaa8e88800000000
def roots_231 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_232 : Nat := 0xffffffffffffffff
def goal_232 : Nat := 0xeaa8e888eaa0e880
def roots_232 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_81
def pairsG : List (Nat × Nat) := [(5, 13), (5, 21), (9, 13), (9, 25), (17, 21), (17, 25)]
def r1sG : List Nat := [5, 5, 9, 9, 17, 17]
def r2sG : List Nat := [13, 21, 13, 25, 21, 25]
def mpG : Nat := 0x3f
def pool6G : List Nat := [9917366342925, 18713325145365, 5570724436245, 18730437121305, 9968703837465, 9917164227853, 5536298110221, 9934411992333, 9917366340877, 5536499698957, 5519117718797, 5536297587981, 9917365556493, 9917366080781, 18713459365133, 5570859439373, 5536498915597, 5519319570701, 18713459104013, 9934545950989]
def xsM : List Nat := roots_81.map (· &&& dom_81)
def goalM : Nat := goal_81 &&& dom_81
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x109c70e2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2222000000000000220022000000000020202020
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_81 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_81 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)], [(0xf0f00000f0f0, 12)], [(0xff000000ff00, 8)], [(0xf000f000f000f0, 4), (0xf0f00000f0f0, 12)], [(0xf000f000f000f0, 4), (0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_81 == dom_81) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_81 goalM u ys) : RunD dom_81 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_81 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_81 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_81 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_81 roots_81 goal_81 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_81 goal_81 := by
    have h0 : isConstB dom_81 goal_81 = false := by decide +kernel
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
end S_81
theorem low_81 : Lower dom_81 roots_81 goal_81 4 := S_81.noCircuit
namespace S_85
def pairsG : List (Nat × Nat) := [(37, 45), (37, 53), (41, 45), (41, 57), (49, 53), (49, 57)]
def r1sG : List Nat := [37, 37, 41, 41, 49, 49]
def r2sG : List Nat := [45, 53, 45, 57, 53, 57]
def mpG : Nat := 0x3f
def pool6G : List Nat := [45239716361517, 54035675163957, 40893074454837, 54052787139897, 45291053856057, 45239514246445, 40858648128813, 45256762010925, 45239716359469, 40858849717549, 40841467737389, 40858647606573, 45239715575085, 45239716099373, 54035809383725, 40893209457965, 40858848934189, 40841669589293, 54035809122605, 45256895969581]
def xsM : List Nat := roots_85.map (· &&& dom_85)
def goalM : Nat := goal_85 &&& dom_85
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x539bb2d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x222200000000000022002200000000002020202000000000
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_85 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_85 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)], [(0xf0f00000f0f0, 12)], [(0xff000000ff00, 8)], [(0xf000f000f000f0, 4), (0xf0f00000f0f0, 12)], [(0xf000f000f000f0, 4), (0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_85 == dom_85) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_85 goalM u ys) : RunD dom_85 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_85 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_85 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_85 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_85 roots_85 goal_85 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_85 goal_85 := by
    have h0 : isConstB dom_85 goal_85 = false := by decide +kernel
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
end S_85
theorem low_85 : Lower dom_85 roots_85 goal_85 4 := S_85.noCircuit
namespace S_129
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 13), (9, 11), (9, 13)]
def r1sG : List Nat := [3, 3, 5, 5, 9, 9]
def r2sG : List Nat := [7, 11, 7, 13, 11, 13]
def mpG : Nat := 0x3f
def pool6G : List Nat := [5510594890503, 9908574291723, 3337273937163, 9917130279693, 5536263637773, 5510493832967, 3320060774151, 5519117715207, 5510594889479, 3320161568519, 3311470578439, 3320060513031, 5510594497287, 5510594759431, 9908641401607, 3337341438727, 3320161176839, 3311571504391, 9908641271047, 5519184694535]
def xsM : List Nat := roots_129.map (· &&& dom_129)
def goalM : Nat := goal_129 &&& dom_129
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x97ca331c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00000000000000a0a00000000000008888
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_129 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_129 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc, 6)], [(0xf000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc, 6)], [(0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_129 == dom_129) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_129 goalM u ys) : RunD dom_129 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_129 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_129 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_129 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_129 roots_129 goal_129 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_129 goal_129 := by
    have h0 : isConstB dom_129 goal_129 = false := by decide +kernel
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
end S_129
theorem low_129 : Lower dom_129 roots_129 goal_129 4 := S_129.noCircuit
namespace S_137
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (6, 7), (6, 14), (10, 11), (10, 14)]
def r1sG : List Nat := [3, 3, 6, 6, 10, 10]
def r2sG : List Nat := [7, 11, 7, 14, 11, 14]
def mpG : Nat := 0x3f
def pool6G : List Nat := [6610123361031, 11008102762251, 3341585681931, 11020936874766, 6640070232846, 6610005460743, 3324355741447, 6622941153031, 6610123360007, 3324473378567, 3311470578439, 3324355480327, 6610122902279, 6610123164423, 11008169872135, 3341653248775, 3324472921607, 3311588281863, 11008169676295, 6623008067079]
def xsM : List Nat := roots_137.map (· &&& dom_137)
def goalM : Nat := goal_137 &&& dom_137
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x25ad4781
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00000000000000c0c00000000000008888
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_137 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_137 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)], [(0xaa00aa00aa00aa, 7)], [(0xf000f000f000f0, 4)], [(0xa0a0a0a0a0a0a0a, 3), (0xaa00aa00aa00aa, 7)], [(0xa0a0a0a0a0a0a0a, 3), (0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_137 == dom_137) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_137 goalM u ys) : RunD dom_137 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_137 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_137 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_137 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_137 roots_137 goal_137 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_137 goal_137 := by
    have h0 : isConstB dom_137 goal_137 = false := by decide +kernel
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
end S_137
theorem low_137 : Lower dom_137 roots_137 goal_137 4 := S_137.noCircuit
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
namespace S_153
def pairsG : List (Nat × Nat) := [(9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [9, 9, 10, 10, 12, 12]
def r2sG : List Nat := [11, 13, 11, 14, 13, 14]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11033973230859, 13232962931469, 9947312754189, 13237240925454, 11046807604494, 11033922702091, 9938706172683, 11038234643211, 11033973230347, 9938756569867, 9934411074827, 9938706042123, 11033973034251, 11033973165323, 13232996486411, 9947346504971, 9938756374027, 9934461537803, 13232996421131, 11038268132875]
def xsM : List Nat := roots_153.map (· &&& dom_153)
def goalM : Nat := goal_153 &&& dom_153
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd8484119
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000cc00000000000000aa00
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_153 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_153 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)], [(0xa0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c, 2)], [(0x2222222222222222, 1), (0xa0a0a0a0a0a0a0a, 3)], [(0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_153 == dom_153) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_153 goalM u ys) : RunD dom_153 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_153 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_153 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_153 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_153 roots_153 goal_153 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_153 goal_153 := by
    have h0 : isConstB dom_153 goal_153 = false := by decide +kernel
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
end S_153
theorem low_153 : Lower dom_153 roots_153 goal_153 4 := S_153.noCircuit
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
theorem low_161 : Lower dom_161 roots_161 goal_161 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_81
namespace S_165
def pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (9, 11), (9, 25), (17, 25), (19, 27), (19, 51), (33, 35), (41, 43), (41, 57), (49, 51), (49, 57)]
def r1sG : List Nat := [3, 3, 9, 9, 17, 19, 19, 33, 41, 41, 49, 49]
def r2sG : List Nat := [11, 35, 11, 25, 25, 27, 51, 35, 43, 57, 51, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := [3380458752779, 53889780095243, 45162269713163, 10072524137227, 3475184495371, 53889778397963, 18730673445145, 54052214479641, 54087348990745, 3475453974819, 3475318716707, 3509679893299, 53958499580211, 54052214475577, 54052483963193, 21066867218745, 54052214485817, 45290749627147, 36323227011851, 18868615711499]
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
namespace S_173
def pairsG : List (Nat × Nat) := [(3, 7), (3, 35), (5, 7), (5, 21), (17, 21), (19, 23), (19, 51), (33, 35), (37, 39), (37, 53), (49, 51), (49, 53)]
def r1sG : List Nat := [3, 3, 5, 5, 17, 19, 19, 33, 37, 37, 49, 49]
def r2sG : List Nat := [7, 35, 7, 21, 21, 23, 51, 35, 39, 53, 51, 53]
def mpG : Nat := 0xfff
def pool6G : List Nat := [3380458489607, 53889780094215, 40764155831047, 5657297494791, 3458004625159, 53889778135815, 18713493574933, 54035034347285, 54087348728597, 3458274104611, 3458071737635, 3509612521267, 53958499579187, 54035034343221, 54035303830837, 21049687348533, 54035034354485, 40892702852871, 36305979770631, 18851435841287]
def xsM : List Nat := roots_173.map (· &&& dom_173)
def goalM : Nat := goal_173 &&& dom_173
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x12268aed
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa0000000000aa000000aa000000a000a000a000a00088008800880088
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_173 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_173 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_173 == dom_173) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_173 goalM u ys) : RunD dom_173 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_173 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_173 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_173 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_173 roots_173 goal_173 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_173 goal_173 := by
    have h0 : isConstB dom_173 goal_173 = false := by decide +kernel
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
end S_173
theorem low_173 : Lower dom_173 roots_173 goal_173 4 := S_173.noCircuit
theorem low_185 : Lower dom_185 roots_185 goal_185 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_129
theorem low_189 : Lower dom_189 roots_189 goal_189 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_137
theorem low_193 : Lower dom_193 roots_193 goal_193 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_145
theorem low_197 : Lower dom_197 roots_197 goal_197 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_153
theorem low_201 : Lower dom_201 roots_201 goal_201 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888, 5, 7)] (by decide +kernel) (by decide +kernel) low_81
theorem low_203 : Lower dom_203 roots_203 goal_203 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888800000000, 33, 35)] (by decide +kernel) (by decide +kernel) low_85
theorem low_204 : Lower dom_204 roots_204 goal_204 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222, 12, 13)] (by decide +kernel) (by decide +kernel) low_81
theorem low_206 : Lower dom_206 roots_206 goal_206 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222200000000, 44, 45)] (by decide +kernel) (by decide +kernel) low_85
theorem low_211 : Lower dom_211 roots_211 goal_211 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000000000000, 37, 53)] (by decide +kernel) (by decide +kernel) low_149
theorem low_215 : Lower dom_215 roots_215 goal_215 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000000000, 41, 57)] (by decide +kernel) (by decide +kernel) low_157
namespace S_216
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 13), (6, 7), (6, 14), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 9, 9, 10, 10, 12, 12]
def r2sG : List Nat := [7, 11, 7, 13, 7, 14, 11, 13, 11, 14, 13, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := [5523412289287, 3320060774151, 3320161438471, 5510645288199, 6618746392071, 3311504133387, 11033855331595, 9938655448587, 13245780264717, 9921425508109, 9947245840141, 9947312949005, 9917248178957, 13215816551693, 9947346439437, 9947245383181, 3350242987533, 13207075228430, 13245830990606, 13237241121550, 5510594890503, 5549199329037]
def xsM : List Nat := roots_216.map (· &&& dom_216)
def goalM : Nat := goal_216 &&& dom_216
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x31d613fd
  | 4, 0 => 0x59359c2e11ffefaf01200217
  | 5, 0 => 0x57e3d3b016bd30490fdaabe9
  | 6, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000000000000aaaa000000000000aa00000000000000a0a0000000000000808000000000000055550000000000000f0f00000000000000ff
  | 0, 1 => 0xff00000000000000f0f0000000000000f000
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | 6 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x87544
  | 4, 0, 0 => 0xa7214a97545a97635
  | 5, 0, 0 => 0xa9764097604a97645
  | 6, 0, 0 => 0xa9764
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x33300000000000000cf00000000000000c0000000000000000c00000000000000000000000000000f3000000000000003c3000000000000003f
  | 0, 1 => 0xfc00000000000000c3c0000000000000c00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb7700000000000005df00000000000005ca000000000000049d00000000000000150000000000000a2000000000000001420000000000000015
  | 0, 1 => 0xfea0000000000000ebd0000000000000ea8
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 11 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 11 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 11 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x57e3d3b002cd65c6
  | 4, 0 => 0x57e3d3b01f38441616bd30490fdaabe907006be501390d86
  | 5, 0 => 0xc3cc1b207006be5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x1000000000000000000000000020000000000001
  | 5, 0 => 0x10000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_129 roots_129 4 s ws hint
  | 1 => checkCutEntry dom_153 roots_153 4 s ws hint
  | 2 => checkCutEntry dom_137 roots_137 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_216 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_129 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_153 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_137 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_216 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)], [(0xa0a0a0a0a0a0a0a, 3)], [(0xaa00aa00aa00aa, 7)], [(0xc0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc, 6)], [(0xf000f000f000f0, 4)], [(0x2222222222222222, 1), (0xa0a0a0a0a0a0a0a, 3)], [(0x2222222222222222, 1), (0xaa00aa00aa00aa, 7)], [(0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2)], [(0x2222222222222222, 1), (0xcc00cc00cc00cc, 6)], [(0x2222222222222222, 1), (0xf000f000f000f0, 4)], [(0xa0a0a0a0a0a0a0a, 3), (0xaa00aa00aa00aa, 7)], [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6)], [(0xa0a0a0a0a0a0a0a, 3), (0xf000f000f000f0, 4)], [(0xaa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_216 == dom_216) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_216 goalM u ys) : RunD dom_216 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_216 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 1 → (Z 3) i = true := z_3_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 3 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 3 → (Z 4) i = true := z_4_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 3 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 3 → (Z 5) i = true := z_5_0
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
def RootG (s : Nat) : Bool := scr dom_216 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_216 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_216 roots_216 goal_216 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_216 goal_216 := by
    have h0 : isConstB dom_216 goal_216 = false := by decide +kernel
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
end S_216
theorem low_216 : Lower dom_216 roots_216 goal_216 7 := S_216.noCircuit
theorem low_218 : Lower dom_218 roots_218 goal_218 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f000000000, 41, 45)] (by decide +kernel) (by decide +kernel) low_149
namespace S_219
def pairsG : List (Nat × Nat) := [(49, 51), (49, 53), (49, 57), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [49, 49, 49, 50, 52, 54, 54, 56, 58, 58, 60, 60]
def r2sG : List Nat := [51, 53, 57, 51, 53, 55, 62, 57, 59, 62, 61, 62]
def mpG : Nat := 0xfff
def pool6G : List Nat := [59623561835838, 54108907320115, 59623646049075, 57407543588147, 64004579080499, 55225700202803, 54126121138995, 59585058257715, 59584990622517, 59632302371637, 57433313065269, 66229372664117, 66229406416181, 54126188508473, 54126154694201, 66194946011965, 54134744955709, 66220631208766, 66220631211326, 64030281773875]
def xsM : List Nat := roots_219.map (· &&& dom_219)
def goalM : Nat := goal_219 &&& dom_219
def NN : Nat → Nat
  | 3 => 3
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x27840a8b16f621e3135343b8
  | 4, 0 => 0xe10825b3c7ea1984680c674b62e83a812d040a84214c67511b54102e
  | 5, 0 => 0xe10825b3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0a0000000000000f000000000000000cccc000000000000cc00000000000000aaaa000000000000aa0000000000000055550000000000003333000000000000
  | 0, 1 => 0xffcc000000000000ffaa000000000000ffa0000000000000ff00000000000000f0f0000000000000
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xc843497534a8534
  | 4, 0, 0 => 0x98534098514098304c98535b98535985325986535
  | 5, 0, 0 => 0x98534
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc000000000000000c0000000000000003680000000000000300000000000000000700000000000000000000000000000ff80000000000000c97
  | 0, 1 => 0xfe80000000000000f870000000000000f800000000000000f800000000000000c70
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe720000000000000e400000000000000b690000000000000b4000000000000005bf00000000000005840000000000000a400000000000000496
  | 0, 1 => 0xfed0000000000000fff0000000000000ff60000000000000fc40000000000000e72
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 13 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 13 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 13 → wireDOK i = true := wireD_ok_all_0
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_219 goalM u ys := by
  unfold cutHitH checkCutByIdx at h; simp at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_219 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc, 6)], [(0xf000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc, 6)], [(0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_219 == dom_219) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_219 goalM u ys) : RunD dom_219 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_219 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 3 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 3 → (Z 3) i = true := z_3_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 7 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 7 → (Z 4) i = true := z_4_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 1 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 1 → (Z 5) i = true := z_5_0
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z_0 i (Nat.zero_le i) hi
  · exact fun i hi => z_1 i (Nat.zero_le i) hi
  · exact fun i hi => z_2 i (Nat.zero_le i) hi
  · exact fun i hi => z_3 i (Nat.zero_le i) hi
  · exact fun i hi => z_4 i (Nat.zero_le i) hi
  · exact fun i hi => z_5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_219 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_219 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_219 roots_219 goal_219 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_219 goal_219 := by
    have h0 : isConstB dom_219 goal_219 = false := by decide +kernel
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
end S_219
theorem low_219 : Lower dom_219 roots_219 goal_219 6 := S_219.noCircuit
namespace S_221
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 35), (5, 7), (5, 13), (5, 21), (9, 11), (9, 13), (9, 25), (17, 21), (17, 25), (19, 23), (19, 27), (19, 51), (33, 35), (37, 39), (37, 45), (37, 53), (41, 43), (41, 45), (41, 57), (49, 51), (49, 53), (49, 57)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 5, 9, 9, 9, 17, 17, 19, 19, 19, 33, 37, 37, 37, 41, 41, 41, 49, 49, 49]
def r2sG : List Nat := [7, 11, 35, 7, 13, 21, 11, 13, 25, 21, 25, 23, 27, 51, 35, 39, 45, 53, 43, 45, 57, 51, 53, 57]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [5510594497287, 3372170554635, 9909111173899, 9934950173965, 5570724433173, 36426306230563, 21067103148331, 45291255707949, 21050191185671, 5570892993799, 3475318715655, 21101998978311, 3312110221575, 40858344950539, 40764158315787, 21067368704779, 40763854107403, 40721407879949, 45119255162125, 9934950706445, 20929999349515, 5536533251853]
def xsM : List Nat := roots_221.map (· &&& dom_221)
def goalM : Nat := goal_221 &&& dom_221
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf38b611f209a85a7
  | 6, 0 => 0x5e605c4a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaa0000aaaa0000aaa0aaa0aaa0aaa0aa00aa00aa00aa00a0a0a0a0a0a0a0a088888888888888880a0a0a0a0a0a0a0a
  | _, _ => 0
def stateW : Nat → Nat
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x65432160653105
  | 6, 0, 0 => 0x653215
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc0000000000000e03e0000000000001f81f800000000001c01c0000000000003803800000000000038070000000000fc7fc7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe0040000000000f23f200000000000df9ffb00000000009d15d200000000004b8ab9000000000024f84f0000000000b47546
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
  | 5 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf05500399f50b6ec5e605c4a
  | 5, 0 => 0xe128ae5ccef65dff9f4327448fde8305758192a37232d4df5e605c4a5b1a3bce4b414c7a42c74d752cc148e129a1cf9b1dc256ee1c411839078af8d9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x200000000000010000000000000
  | 5, 0 => 0x400000000000000000000000002000000000000300000000000000000000000005000000000000000000000000050000000000002000000000000500000000000030000000000000000000000000400000000000030000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_185 roots_185 5 s ws hint
  | 1 => checkCutEntry dom_203 roots_203 5 s ws hint
  | 2 => checkCutEntry dom_165 roots_165 4 s ws hint
  | 3 => checkCutEntry dom_201 roots_201 5 s ws hint
  | 4 => checkCutEntry dom_161 roots_161 4 s ws hint
  | 5 => checkCutEntry dom_81 roots_81 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_221 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_185 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_203 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_165 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_201 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_161 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_81 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_221 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_221 == dom_221) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_221 goalM u ys) : RunD dom_221 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_221 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_221 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_221 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_221 roots_221 goal_221 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_221 goal_221 := by
    have h0 : isConstB dom_221 goal_221 = false := by decide +kernel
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
end S_221
theorem low_221 : Lower dom_221 roots_221 goal_221 7 := S_221.noCircuit
theorem low_222 : Lower dom_222 roots_222 goal_222 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 12, 13)] (by decide +kernel) (by decide +kernel) low_161
theorem low_223 : Lower dom_223 roots_223 goal_223 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_189
theorem low_224 : Lower dom_224 roots_224 goal_224 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 10, 11)] (by decide +kernel) (by decide +kernel) low_165
theorem low_225 : Lower dom_225 roots_225 goal_225 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000, 5, 21)] (by decide +kernel) (by decide +kernel) low_193
theorem low_226 : Lower dom_226 roots_226 goal_226 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 6, 7)] (by decide +kernel) (by decide +kernel) low_173
theorem low_227 : Lower dom_227 roots_227 goal_227 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000, 9, 25)] (by decide +kernel) (by decide +kernel) low_197
theorem low_228 : Lower dom_228 roots_228 goal_228 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_216
theorem low_229 : Lower dom_229 roots_229 goal_229 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff000000000000, 19, 51)] (by decide +kernel) (by decide +kernel) low_219
theorem low_230 : Lower dom_230 roots_230 goal_230 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000, 5, 21)] (by decide +kernel) (by decide +kernel) low_216
namespace S_231
def pairsG : List (Nat × Nat) := [(33, 35), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [33, 34, 37, 37, 37, 38, 38, 41, 41, 41, 42, 42, 44, 44, 49, 49, 49, 50, 52, 54, 54, 56, 58, 58, 60, 60]
def r2sG : List Nat := [35, 35, 39, 45, 53, 39, 46, 43, 45, 57, 43, 46, 45, 46, 51, 53, 57, 51, 53, 55, 62, 57, 59, 62, 61, 62]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [46429506053923, 59589386972451, 45244160880167, 57433278593845, 66181992234557, 66229018764094, 42031191566115, 63952703597347, 46339109825827, 59516303651619, 46326527963939, 45243876391203, 40828784556835, 64004310314535, 59606263086631, 41945526517287, 45321505022763, 46369090250539, 59550547129131, 63961629080363, 45330095222315]
def xsM : List Nat := roots_231.map (· &&& dom_231)
def goalM : Nat := goal_231 &&& dom_231
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x42b86bad
  | 5, 0 => 0xfe09cbabd129852f918de1a36e60441f64e03a7f425dde34169ce0f10854d8be
  | 6, 0 => 0xd4369f1ac5ee96e7b393d88a656bd490048b280d009e3c06
  | 7, 0 => 0xbe37fa2f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000a000a0000000000055ff55ff00000000555555550000000033333333000000000fff0fff000000000f0f0f0f0000000000ff00ff00000000
  | 0, 1 => 0xff00ff0000000000fcccfccc00000000f0f0f0f000000000f000f00000000000eccceccc00000000cccccccc00000000aaaaaaaa00000000aaaa000000000000
  | 0, 2 => 0xffff000000000000
  | _, _ => 0
def stateW : Nat → Nat
  | 4 => 29
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x107b5695
  | 5, 0, 0 => 0x83dcd52581052420583daa499a0f6a922683d8a49da0f6a9256041e91854107a8815
  | 6, 0, 0 => 0x41ed48d4107b544583dac52580f6a928583daa49d8107a9215
  | 7, 0, 0 => 0x107b5495
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c00000000000000000000000003fffc7f0000000003fe3c62000000000325f39d0000000000ffcfff0000000000e3cf8300000000001fc07f
  | 0, 1 => 0x3e03f800000000003da3c6200000000031c307c00000000030030000000000000da0c620000000000da0c62000000000001c39d000000000001c000
  | 0, 2 => 0x3ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x10c913c000000000100110800000000029ee8770000000002902840000000000125931800000000006fc6b7000000000063468300000000000ec037
  | 0, 1 => 0x3f13fc80000000003da7def00000000039cb97c00000000039039480000000003da7def0000000002da6ce700000000016fd7bf00000000016fc210
  | 0, 2 => 0x3ffc210
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 16 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem wireD_ok_all_16 : ∀ i, 16 ≤ i → i < 17 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 1 16 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 17 → wireDOK i = true := (range_split wireD_ok_all_0 wireD_ok_all_16)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 54
  | 6 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xbe37fa2fa72b81d278d5977a
  | 5, 0 => 0xf883e4aaf3fc0e8cec36395ddbed3bd2db119fa0d639f915ca328ef0bfed88b2be37fa2fbbea86bdb92500eab7200186b2bbb247abbf026eaa8f4c3ca5b0162ea557716e97be3ee695a507ef90db66e684bf332e7b6a797b76258d7a6d2271486afb044169fc827b69e7b28166dfdbb45ac7b2eb51c3269d4e4acb2249fc9ef747deea9144f35e0f4106720840c3ab3d3cd8e25036e80aa035f71db931fcd2722b4ae6582750450a21be2bba20a6c4b320417aa9187c0be7186d767c12ed1ed80be420150b87d7e608846f4a07d651160656cce90278408b
  | 6, 0 => 0xfea03031c3c729e0be37fa2fb433ea05ae66e979aa8f4c3c95a507ef79aa470971399c1b63faa34d45025efc3bd8c2aa37e8d8272f061eb41f3caa08153c135015328dd80b87d7e600fff5f6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10000000000000
  | 5, 0 => 0x300000000000030000000000003000000008010200000000000010000000000000000000000000800000000000030000000000003000000000000500000000000050000000080100000000000a100000000000000100000000c010500000000801000000000000007000000000000300000000000000000000000004000000000000600000000c810000000000c010500000000000020000000000003000000000000400000000021000000000006100000000000000300000000c010200000000021000000000000002
  | 5, 1 => 0xc810000000000c810000000000c01050000000000004000000000000000000000c01020000000006100000000000000200000000000000000000002100000000000000300000000c810000000000c010200000000000030000000002100000000000000100000000000050000000000001000000000a10000000000c0105000000000e1000000000000004
  | 6, 0 => 0x300000000000000000000000000000000000000000000000000030000000000005000000000000000000000000020000000000000000000000000500000000000030000000000000000000000000200000000000000000000000000000000000000000000000000020000000000006
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_219 roots_219 6 s ws hint
  | 1 => checkCutEntry dom_218 roots_218 5 s ws hint
  | 2 => checkCutEntry dom_206 roots_206 5 s ws hint
  | 3 => checkCutEntry dom_203 roots_203 5 s ws hint
  | 4 => checkCutEntry dom_85 roots_85 4 s ws hint
  | 5 => checkCutEntry dom_211 roots_211 5 s ws hint
  | 6 => checkCutEntry dom_215 roots_215 5 s ws hint
  | 7 => checkCutEntry dom_157 roots_157 4 s ws hint
  | 8 => checkCutEntry dom_149 roots_149 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_231 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_219 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_218 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_206 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_203 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_85 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_211 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_215 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_157 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_149 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_231 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_231 == dom_231) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_231 goalM u ys) : RunD dom_231 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_231 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
private theorem z_3 : ∀ i, 0 ≤ i → i < 0 → (Z 3) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 1 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 1 → (Z 4) i = true := z_4_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 8 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 8 → (Z 5) i = true := z_5_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_0 : ∀ i, 0 ≤ i → i < 6 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
private theorem z_6 : ∀ i, 0 ≤ i → i < 6 → (Z 6) i = true := z_6_0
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
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 35), (5, 7), (5, 13), (5, 21), (6, 7), (6, 14), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (12, 13), (12, 14), (17, 21), (17, 25), (19, 23), (19, 27), (19, 51), (20, 21), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 5, 6, 6, 9, 9, 9, 10, 10, 12, 12, 17, 17, 19, 19, 19, 20, 22, 22, 24, 26, 26, 28, 28, 33, 34, 37, 37, 37, 38, 38, 41, 41, 41, 42, 42, 44, 44, 49, 49, 49, 50, 52, 54, 54, 56, 58, 58, 60, 60]
def r2sG : List Nat := [7, 11, 35, 7, 13, 21, 7, 14, 11, 13, 25, 11, 14, 13, 14, 21, 25, 23, 27, 51, 21, 23, 30, 25, 27, 30, 29, 30, 35, 35, 39, 45, 53, 39, 46, 43, 45, 57, 43, 46, 45, 46, 51, 53, 57, 51, 53, 55, 62, 57, 59, 62, 61, 62]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [59554841959726, 36306183984903, 3312259572487, 48499142366477, 30860046968589, 5755879237390, 18924029483797, 30860280929045, 22201157629205, 6670789721621, 63854288447259, 28691388640795, 18804273525531, 45222584452899, 3444900707875, 57257118469683, 3513722932743, 13216086112007, 28669729707275, 36525309369099, 45312912989731, 48418142240269, 6610662329111, 13207933894157, 66053310591765, 59456207329559, 9990567770379, 61616307778837, 48559053540654, 21037069504046]
def xsM : List Nat := roots_232.map (· &&& dom_232)
def goalM : Nat := goal_232 &&& dom_232
def NN : Nat → Nat
  | 3 => 5
  | 4 => 22
  | 5 => 37
  | 6 => 66
  | 7 => 86
  | 8 => 12
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xee993be9eb26a6f3bca78d4cb692cb5f1058068c
  | 4, 0 => 0xefee657be9b00d0be7fc0bd4cd9876bdacdc4123aacc7768a9b082b67f10b4d764c8cd1e5a67fae65787808546aa46d23dd6413c3acc6fc63a63ac46275db1ea240fc6cd1d01abd31626e57a10cf33b40d65b2780aba71c7
  | 5, 0 => 0xf8ed8809f6a42895e868a5dce662ce3ac603ec53b8f07386b7040deaab23472da9a50039a6c485d8a651912a9a4daa319835a39c7d4f84c87a5dd4f670129c356c3eb1266b95a9c960c1da05561a377f51ddf39e51366c244c364c38412f38003c23b23c37898c242e0fd3152bde758d26a3da7121c01d251f0bb4fa163051d712e5cb990ca3b5de0c66dce60676f1a70396de05
  | 6, 0 => 0xfb2a5f25f995223fe54f2f0ae40862a6e03bd2b0dc74d112dbd89310cfdf5c60cec51a43c6fa342cc59019a2bf841f7dbdb9d104b025d5c5ae7a07f8a07371779d5fdbe69522500393d9ac5892f9ae429112e7898bb1328c88a2ca0487303edc85b9af858577d88580061bf5769030626dda2e4767dc70a05f4b4c0b5f16df6a5d186c3658d7e68458c63d8856c1f2db5372c9bb51f858f94f852c6d4a64fe6e494d6eaf45e12de845d63c98459a7aba459296bf4542975a3cc98e2537a5ab2f3582312933eb7d55338b4d172ee1f1b5245478e61fd503bc18917f94181b10ba146dd67813b13c8e1280b1f6120456090828fed705d2cb950524aa2c00bec912
  | 6, 1 => 0xfe9f3493fe6faf54
  | 7, 0 => 0x97e4107294acc952913e368f8cb80d3c8c0b847c8ac1d32884d0ab2d81d287037c1b050476abcfae7596bf2d71ca993c686021f6679e3ab8664a2e4d63d8096f62125aeb60c081b75e6214035a0f56b1567ab1f456713ef9555e780a532b31af52c6dafb51529dc44d2f3c8a4c8d80f447e5621747aec13b46f3f1d64359614842a809fe40f62fdf386dc675376a4f6936209e1535a9aa79313507a62ceb381e2b537948292e66d928f2496d2668afb324bad1af21f40ce020bd10b4207787b81c02e4e519e4b47719b15e681983ef5b1803566017c2485d169ad4dc1444561112a036a611c9fc590f88aeee0db6ae630cf6d65706c8af810451cc9a0355f045
  | 7, 1 => 0xfebb539efb23d5c7f9dd0963e6eaac2bdccedae9d7fdd228d0bc3a17cd52d7cdc58557c3c4cca2acc11b76cfc060a091bf75efa6b0b62913af359018ad70d8e4aa7319c3a8fc3611a888922ba185d9499ce2885c9b4c7f42
  | 8, 0 => 0xeab44034d8af2972d43a869fc68acfd0b749d50a8302b3d677cbd18262a89ff744efaef6448b58423e51fe3b3d084ce7
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a030303030303030300ff00ff00ff00ff00f000f000f000f000cc00cc00cc00cc000f000f000f000f
  | 0, 1 => 0x55555555555555553333333333333333303030303030303022222222222222220fff0fff0fff0fff0ff00ff00ff00ff00f0f0f0f0f0f0f0f0f000f000f000f00
  | 0, 2 => 0xa0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0a08080a0a08080a000a000a000a00088aa88aa88aa88aa888888888888888855ff55ff55ff55ff5555777755557777
  | 0, 3 => 0xaaa08880aaa08880aaa00000aaa00000aa88aa88aa88aa88aa80aa80aa80aa80aa00aa00aa00aa00aa008800aa008800a8a8a8a8a8a8a8a8a888a888a888a888
  | 0, 4 => 0xaaaaaaaaaa00aa00aaaaaaaaa000a000aaaaaaaa00000000aaaaa000aaaaa000aaaa8888aaaa8888aaaa0000aaaa0000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0
  | 0, 5 => 0xccffccffccffccffcccccccccccccccccccccccc00000000cc00cc00cc00cc00c888c888c888c888c3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaa
  | 0, 6 => 0xeeeceeecaaa0aaa0eeeccccceeeccccceecceecceecceeccecececececececececcceccceccceccceca0eca0eca0eca0eac0eac0eac0eac0cfcfcfcfcfcfcfcf
  | 0, 7 => 0xfa00f800fa00f800f888f888f888f888f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0a0f080f0a0f080f00ff00ff00ff00ff000f000f000f000
  | 0, 8 => 0xfcccfcccfcccfcccfc00fc00fc00fc00fafaf8f8fafaf8f8faf0faf0faf0faf0faf0f8f0faf0f8f0faaafaaafaaafaaafaaaf888faaaf888faa0f000faa0f000
  | 0, 9 => 0xffaaff88ffaaff88ffa0ffa0ffa0ffa0ffa0ff80ffa0ff80ff88ff88ff88ff88ff0fff0fff0fff0fff00ff00ff00ff00fcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0
  | 0, 10 => 0xfffff000fffff000ffffccccffffccccffff0000ffff0000fffcfffcfffcfffcfff0fff0fff0fff0fff0ccc0fff0ccc0fff00000fff00000ffccffccffccffcc
  | 0, 11 => 0xffffffffff00ff00fffffffff0f0f0f0fffffffff000f000ffffffff00000000
  | _, _ => 0
def stateW : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 60
  | 8 => 53
  | 9 => 46
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80b92a0470d92a04b1057204b15d5a04b14d5a44
  | 4, 0, 0 => 0xa2e172540b55c375ca16c385c8d02b85c9501e5ace172540b55c2e4c816c405ca102d8aaf191d5b0e1b2840b629c25c9169385ca12ad770b92a05b0fd7282ab629c15ca16c4a82b8b2d8af4d5a85
  | 4, 0, 1 => 0x2c385ca0fad874b919b5b155f2e40b62bc25c816c4d8ab942d594a53995
  | 5, 0, 0 => 0xaaf1c2e4a81add594d14a86b155c2e4a81ac55a6f97286b155c2e4049aac470b96a86b129e2e4681ac4a82f17286b15e9c25ca1ac569ce17286aae172d5081ac4a78b911860162aca54a16c4a86b94236b0fde2e508dac4a78d519b6
  | 5, 0, 1 => 0xb14dc2e508dac4a78b941f60162ab95ca16c385ca101e6b159c2e5081ac5578b0e966b15683c64a18058a4e172850162aae50296d5578b141d60161e2c44756c5770b94206b13de2e5069ac4a8ab91966b12a4a94465ac3c70b919b6
  | 5, 0, 2 => 0x2c5170b94206ab4dc2e4a81805570b92a05b355c2e5081ac5370b94246
  | 6, 0, 0 => 0x162aae1e241b58ad29ebc5ca1ec5594f17280ce02c4a78b94106b15653c5c6ccb80b15a9b85ca18058aaf078e06c02c5694b878960162aca60a03b00b155eae5009ac5594f17282ef62aca78b141d7b15654952a01bd8ab41e2c5059c058ab29e2e42d6284a78b911d7
  | 6, 0, 1 => 0xb15653c5ca0e380b155e3558a1ac4a78b94232ae02c5578b141d6b1565bc5ca0dbd8ab29f3c5ca1c058ab11c2e50d62aca78c572870162aca78cd4358ab4dc2e5081c058ab4162812d62aca93194a87b15a53c6aa0dbd894f17284625ec5595254a832e02c5570b94206
  | 6, 0, 2 => 0xb129e2e508c8380b156549523dac5678e172836e02c5570b940060162b4a50384b58ab4dc2e5049ec56a6f1c2e50f62aca78b94137b15a54478b94380b1569b85c3dac5394f172846f62aca78c14127b15a53c5ca103d89f29e2e508dc058a529e2e50c02c5594a54046
  | 6, 0, 3 => 0x162b4a783c7358ab29e2e5061c058af4dc2e50d62ad38ee17287b15653c5ca10b80b1297284625ac4a78e172848e02c565ca04836b129e385ca11b80b1569ae502dac5694f17280ae02c4a78a118e6ab4e53c5c950380b129e2e466d8058aaa070906d62abc70b94207
  | 6, 0, 4 => 0x2c5594f172024e02c55a6e140e6
  | 7, 0, 0 => 0x162aca5ca048370162aca78b940d70162aca78b948f70162ad378e17287b15653c5ca090980162aca78ed72870162aca88f172870162aca78e140e7b15654978b941b80162aca78b878970162abc5ca0d8370162abc5ca01817b1569ca78b942080162aca5ca541670162ad378b940370162b4a78b94167
  | 7, 0, 1 => 0x162aca5ca04887b15654978b940380162ad094f140e70162aca78b878e7b15653c5ca070980162b4a78e172870162aca70b940970162acc94f172870162aca5cb140970162aca92f14a870162aca78b940c70002c5694f140e60162abc70b941b70002c5594a070960162abc5ca0b0370162b4a78b94037
  | 7, 0, 2 => 0x162aca78b941170002c555ca04836b15653c5ca541b80162aca78b94007b15653c5ca0d8980162aca78b940570162ad094b94097b1569ca78b94a88b1569ca78b941280162abd78b940370162abc5cb140370162ad394f170f70162abc5eb94037b15684a78e172880162aca78c172870002c5694b94096
  | 7, 0, 3 => 0x162aca78b940470162aca90f17287b1569ca78b941b8b15653c5ca540380002c5594f078e60162aca78a07097b15653c5ca04838b15653c6ab941b8b15653c5ca0d8e80162aca78a070c7b15654978b941980002c4a78b942360162aca78d572870162aca78a070d70162aca78b941d70162aca92b94097
  | 7, 0, 4 => 0x162aca78a0d8e70162aca5ca070970162ad394f140e70162aca7af172870162aca5ca048570002c5595254a860162ad094f170f70002c55a6e172860162aca5ca090970002c5694f170f60162aca78b941470002c5594b878960162ad494f17287b15653c70b941280162aca8ef172870162aca78e170f7
  | 7, 0, 5 => 0x162aca78b942070162bca78e17287b15654778e172880162b5394f172870162aca78b940b70162aca78b94087
  | 8, 0, 0 => 0xb15684a78b94380b15a53c5ca18058ab2972812d62aca78e172870162aca78a07358ab29e2e506dec55a729e2e50f62aca78b940e7b15653c5ca543d8ab29e2e5049c058ab29e2e1ed62aca78b94097
  | 9, 0, 0 => 0x2c5594f17286
  | _, _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc20c0230e180700001c39d00f873f00001c38100f870700021c38108187000001fc07f07f80ff0001c007c07000f80001a006206e00c700003c00300f8007
  | 0, 1 => 0x3fe3c62ff078c000325f39dc91e73800304301cc10603800001c39d0018738000ffcfff3ff9fff000fc0ffc3f01ff8000e3cf8338f9f07000e00f803801f00
  | 0, 2 => 0x1c01d00f803f00000001c00000380000000000000000000000000000000000001c01d00f803f00000000000e0007003fffc7fffff8ff003fe3fffff07ff8
  | 0, 3 => 0x38000e070700000038000007000000003800000700000000000000000000000001c00e003f00000000000e0007
  | 0, 4 => 0x1c39d000070000001c39d000000000001c39d000000000001c00000f800000001c00000f800700001c00000f800000000039c00e073f00000039c0000738
  | 0, 5 => 0xdfcc7f37f98ff000da0c6236e18c7000da0c620000000000c00c00300180000000000000e000700039c3e10e187c000018006006000c000001c39d00f873f
  | 0, 6 => 0xda0ffe0000738000da0c6236e18c7000da0fe236e1fc7000da0c7e36e18ff000da0c6236e18c7000c00c1c30018380001803e006007c0000fbcfe33ef9fc7
  | 0, 7 => 0x3003000c006000003003000c0e60070031ff07fc7fe0ff0031c307cc7060f8003183060c6060c0003003000c00600000303f003c0fe007003003000c006000
  | 0, 8 => 0x3da3c62f6e78c7003c03c00f0078000031df07cc7fe0ff0031c33fcc7067f80031c307cc7060f800301f39dc0fe73f00301f000c0fe007003003000c006000
  | 0, 9 => 0x3e1ff80f8fff07003e03f9cf807f38003e03f80f807f00003e03f80f8e7f07003e3ff83f8fff07003e03f80f807f00003de3c7ef7e78ff003dc3c7cf7078f8
  | 0, 10 => 0x3fff000fffe000003ffcc62fff98c7003ffc000fff8000003fe3ffeffe7fff003fc3ffcff07ff8003fc0c60ff018c0003fc0000ff00000003fa3fe2fee7fc7
  | 0, 11 => 0x3fffffff807f00003ffffffc7060f8003ffffffc006000003ffffff0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x42448310c09060006fc6b71bf8d6f00063468318d0d0600021020008104000000ec03703a806d0000c803403280690000a402702a004d0000240030080004
  | 0, 1 => 0x2902840a405080001259318491a630001049118410a230001259318491a6300006fc6b71bf8d6f0006d86b41b78d6b00063468318d0d060006106801850d02
  | 0, 2 => 0x10ed13f43aa27d0010c913c432a2790010c8034432806900100110840022100004ec4b713e896f0004a44a712e094f0029ee877a7ad0ed002903948a407290
  | 0, 3 => 0x16d86b45b78d6b0016d82105b784200016b57af5af2f5f0016917ac5a72f5b0016117885852f120016106805850d020014ed5bf53eab7f0014a55af52e2b5f
  | 0, 4 => 0x16fd7bf58d2f160016fd7bf40822140016fd7bf00800040016fd3185bfa6300016fc6b75bf8d6f0016fc2105bf84200016fd7bf5bfaf7f0016d97bc5b7af7b
  | 0, 5 => 0x2deecf7b7ed9ef002da6ce7b6e59cf002da6ce70080004002d02cc0b445982002da6ce7b6e59cf002b92a64ae354c9002982864a6250c90016fd7bf5bfaf7f
  | 0, 6 => 0x3ffffff5bfaf7f003ffeef7fffddef003fb7feffef7fdf003defdfff7efbff003da7deff6e7bdf003dcbdfcf76fbfb003f93fecfe77fdb002fb6ee7bef5dcf
  | 0, 7 => 0x3f13fc8fc57f92003da7deff6e7bdf0039ef97fe7af2fd0039cb97ce72f2f900398396ce6272d90039cb97ce72f2f900392794be487294003903948e407290
  | 0, 8 => 0x3da7deff6e7bdf003d03dc8f447b92003fffffffffffff003fdbffcff7fffb003fdbffcff7fffb003fffffffffffff003fffffffffffff003fdbb58ff7f6b0
  | 0, 9 => 0x3fffffffffffff003fdbffcff7fffb003fdbffcff7fffb003fb7feffef7fdf003f37fcbfcd7f96003f13fc8fc57f92003defdfff7efbff003dcbdfcf76fbfb
  | 0, 10 => 0x3fffb58ffff6b0003ffeef7fffddef003ffc210fff8420003fffffffffffff003fdbffcff7fffb003fdaef4ff7ddeb003fd8210ff78420003fb7feffef7fdf
  | 0, 11 => 0x3fffffffcd7f96003ffffffe7af2fd003ffffffe487294003ffffff0080004
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 92 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wireD_ok_all_80 : ∀ i, 80 ≤ i → i < 92 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 12 80 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 92 → wireDOK i = true := (range_split (range_split wireD_ok_all_0 (range_split wireD_ok_all_16 wireD_ok_all_32)) (range_split wireD_ok_all_48 (range_split wireD_ok_all_64 wireD_ok_all_80)))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 92 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 92 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with | zero => rfl | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 60
  | 6 => 452
  | 7 => 424
  | 8 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xbbe216ec5c59703b5a1405d8
  | 5, 0 => 0xfb1f7a62f5f9f1cdebf6128deb256f3ce1aaea2ece9226c7c3d9d5b2c37fce60b30a9f8cabaf26eda2916d92a1d63dc69ca40fe88eb07c6d7ddf3ae27597983471ca993c7129523b70c62b2569904ec962e69bc961e10efa58dc709b56c1f2db55f2918a4f45f4534f1ed3a44e79e3114d3fb8624bdfbead4b29c4b94707d71e45654c2344c8241f43ecfe4b40c35c7e3db5408d3d3258a73bc6fd8239062e8637a5ab2f36e54b9a3628707533ebd1702d9b35142d6cc90c2c0d7d0d2bbcb1412956133029043e312087bc471e9d28f41d02e8df15176c4111856bbd0ff82d630e718e130d1e827006a5eaea02b63eae
  | 6, 0 => 0x145e7f49143df38c14345121141a49b213a474e1138f3c1d1341152f13277c4412e5b16c12ded9d71212edd91182c6e9114f891e1113be0a10fafe6d10f4211f108dfb000ea563de0e7b5b730e4c86550debc1390d8687440ce919930c76b2fc0c2a1a3b0bf759b40b93bcd70b02a6ba0ad79ab60aa2c7e60a868e460a3edfed09951e78095e84ee094b957108f32fe808d38c960844e06f07cf1bbc077cf015075016a5073e6337072f6d55070b6e2706d1652506487f4b06378bd005eb793805d3351c0436b17103cba3fb0345785702dca5f102d338cd02828f6e0240b0b90220bdc801a92f72019520ef016d7b8201681c0c01271ba7007eb388006abd04
  | 6, 1 => 0x3462b55c3456a4b4338a1e19332b6cf031f34f6831da1a7e31c427d7314fc4ae2fae3fae2e7596672e70df342ddc07642d7eac952c2031b22b32a9b928f2496d28ebeb2e28d62a6228bcab8d27a2b1ad275a127a26f1d26026b8bfe526a6ede525ccd42025a2fee7248db16a23be33a32380f572225735b922488b2121e407f021bc88db21a37132213ed20720c5df982086ec832039fdd71f2d38701de501eb1dd9276e1d9638b71d5a1b4b1d0839f91b0c122d1adeceda1aa2b16e1a2cecd819c896241929eff61922a38d190d0e0418dea9f71841966d181917b417ed39d91788e32516f1fadc169411ed168790ac165c8824165bdebe15bd709a15b01190
  | 6, 2 => 0x4cca48f44cc5a2b54c9ed9d94c3ac3c24c17e98e4be198184bd5d5044bbfbeb24b79f5d14ad910d74a8332e94a21983548a1a3a4489cb0184897f058489483274821a6fa47398a3046eac89e468c48ae45dc9cc345396ba0453591d244f4c6ba44efaef644e3171544d9360a44d4d4f5448b5842441369d343de9dd34329027d4328f2a34275256c423b0fde419ad8b2417c5d42403284943f8b2cfe3f4b285f3e9204e53e51fe3b3dc9cee23ce410fd3c904c443bcd60b43b18dcb33aa265f23a8b1d073a72626c3922fce73899aedb3794c3e2376e3e7a36d8baba3664ee0d364d3cf43641f86235fdbf9935f050a63580382335389f973509c94934fbe5a1
  | 6, 3 => 0x689eda76686021f6669ae63a664a2e4d6606f81565fdfdb165df9c01653bc9c4649f79ed644e89ce63d7f559637b013d622643676218058a6186cf60612bbfca6016a8c95f734c1e5ef5b1065e8b8a475e7bfcba5de9039b5da496675d915def5cfc81f05cc7f3d45c0aab315b9966485ab2002b5a75721d5a1089f75993d6c35953d7a65946e8c75755a50e56e58c8b5695158656713ef9566b4e9155e2737255abb408558d2968552853955518170654f1735f54bb1162540f9d765344c02b52b519165270e9b850a6c5dd509f321e509b8e2150553fe4504b97f04f13a1e44e5aaf8b4e4076434e39dea64e1e03284dd32b9b4d29f9694cfa2ad14ce677cb
  | 6, 4 => 0x89f2d53c89e610688989eba589149b3088fdc06b8786dcb9876c4c7d86fdf8f88614974685ae3d068588502c85037d40840206a983b3b3f683386b8d8302b3d682f7a9aa82f711c7825e62e780f382ad807da9b3806fd1937fe457a97f9ad7a77dfbb1b07dbbec7d7c2a65757bb6e20f7b6d2f047afac6a87aa44c237976ef1679245e39789ffcfc7891b1e4785227db7752f08076113b6775e78a2a74bcc57d74415c4d741bf1d373964a8973376ffa72eb043272c4cf5c724a4b91724243a3721a989471fe05ed71e224f471d35f8e70baa8a8703978876d5d4dc16d4f0de56bc738476ae2ea6a6a962b246a8fd3f169acb95069904ec9695abbd068a8fe1a
  | 6, 5 => 0xb4cc6c9eb4c8726fb2e7a71eb26ea8d3b242d2e4b2110892b0c74a2eaf7e4e4baeb1faadadce3011ad960f28ad75e7d7ac451088abacb455aaeb2637a91bd208a76b4f4da7381182a6e386d1a6768364a600dd48a5bed7a8a55e128ca51dfaf1a50155e6a3574954a2b12677a2669114a177ed5aa068cacba010042b9f2140e59edaeba19e99574a9e9660029dccd3d09da9a9399ce2885c9aac9e129a1c8ce897fc6082958263799556de6894efa0aa94b46c49946f5c0e93d611bd9309a0c392a2d2b29263d170914a5a3a9141ad0d90d037818f40cfbb8e92f05d8dff31bb8cbfc9ad8c764e5c8c5fd6378bfb7f8c8b7137ab8b3cfe498a9576cf8a475fed
  | 6, 6 => 0xf86f5b1ff760f6a9f64d0fc0f4ac399cf3487b4df323257cf0dc4d18ed0f2146ec9aa4e8ebe2db01eb076764eab44034e76ac327e6f32fdde693d23ae5e979e2e5535629e542f83be466cd84e24b622ae10c9ceddea7ac56dd45fa46dbf99c90db8fa3d3dac1be6ed9ae7c6fd8af2972d532849fd43a869fd3c079edd2b65212d206e14ad1b8de81d0ac3527cf6ae6fbcf338479ce9c234ace0b07cdcd54cf9acd12079fccdc6cc3ca288e20c9706850c8d25319c8a301e3c7dbd7ccc4cca2acc4596798c281ebabc183cdaac0f20695c0ddf788c0033078be3bf042bdd10cd9bc886154bc419361ba47a138b95247afb934748ab8feb566b8c55b4fb749d50a
  | 6, 7 => 0xff99db15febb539efda4bc6dfaeb22b7
  | 7, 0 => 0x1a52295d1a51558f1a28899f19edd2a919b22bfc196926bf194d07b4184d71d41742223f174164871703b38d169f5cd914c25be714755aa7141f8fdd13b478a2133606d912fd05a512c7ac7e128177ed126ac74e11f546a6116093e110eee49c108a8de81000623e0f970d4b0f4142b50f1c517e0edcd7070ed133ec0ecd7e060eccb7400e62c7b30e532e160e50224f0de1f81f0d359d660c9500f20c041eab0b8daa5b0b8bbf6b0b203b970aeb161509d69a710907828d08719fb80801277907f0d02407e6419707852a5a0769545207540f080737ed1e0499b2c1046cf47e03e5727603a5f4b30346c6ec0327c54502fbbdeb020fff7e01c0cf2f002f4827
  | 7, 1 => 0x358af98e3578c84e34bca48e33740dd1327c9e7a31c32ec331b30d7c31701ec5315f0dca3092a0e230797d6f3002663c2ff1212a2ff00c9c2fc81c1b2ee5f83b2eb8b4e82dbb214e2cfda1512ad82ba32ad2a9b42aa9504829e93d172990644b29667be1292c0d9727d93e0027819342276f815f26c74c0626b60929250869ae24f1d90e24c4815c24ba3ed6244d7067241a19e7237a559e232623972315feea225227cd2238b79e2222d264220a9a9b21d460ea21a9023c214b2741213fea012136416c1feab86f1f28e87e1eb180c41eaec2be1e21c84f1da3c2791cdca4e31cc9b3b41c91f0b51c7f660e1c1160c61b9b06e31b92f38f1b54b30e1ae55435
  | 7, 2 => 0x52e1023b52c780f052652dd55264f30151646639506e3a1a5046c44250429db54f85907a4f1c75a54c8364a34b43cfa04b36c4a04b0d46544ac95c654a1cb69d492e513d4749554c472d13a3470ecdb246ce9687465f78f845d1eda1455fb1d0452bb7f64488eff64323f83b41cd32dd419ad8b2417604ab4133469f411da5b740fd5c89408d44063ff1a89f3f14e4603ecd8cab3e0800243da3a9703da141243d32d0403d0bb5b13d084ce73c8dd9ac3c5cd0913c394efb3bcc4b8e3b6b92a33aa5adab39c95bf0395780d439559c2f3913ae5c38f32a203860df7e38495668380b1a5e37fc88ca37a8b67b36a016f73661bf25363bc0433627b04f35db2393
  | 7, 3 => 0x71e3fb21711403f870821968706ffaba701786986f9675c96f36b6b86d97aec66c8cdfa26c33a3606bf2d3266bbf6b7e6b58cb236af4746f6aeac5db69904ec9697c3983688b911167af13ba67a3692b6722ad0067108e526608c413655e0be164bb1a6864894ca36438425e63ff7f47630363cc62a89ff7618d5a7e61318505611f665760a42f02604bbc7e6014a9d05ff63ef25faaa4325f6ce3e65eec2d245e471a635dfdbd4f5d319ff65c6c86d75b1760205ab5abb15a910ab55a5fb9955a24f22f59d31add59af2fc258bcfd2358871ddb58652e3d57c46348571071d55656782a564fc878564cc3ef55b00d5b5516b86d5514da2a545907f8538ed0be
  | 7, 4 => 0xa42a80b8a3d3d878a203df1fa039bc459f36c9de9ec6680a9e2954c09c08a19f9bed4a379bea8a5f9bca85189b87d20b99f9d8c3989ed46797a2ad8897181da9967edfc895d47bb295546bd09542aab194ffe11f9492ddb293a06ffc9244de8392427637911bcb6190dec3a28f9730f68f0252678ed4acb68cac4f718b3625d8895dd9a188c8f860888801688695eaf185e77d9d84fccbd184135e9584013fe783b31a7d83490ab08128f3f37f2d59fd7f1e4fa97c40e7c27bdc910e7b84bff87b4367897a7938dc7a51c30479ff8fe978e4f5a27858dcaa776a85b4768e6365764d3db575a3370775910ad37547f2db74b31bd7748bed82745985b373793d24
  | 7, 5 => 0xd3ba0645d1c77aa0d0657b73cff609b7cf54f589cedaf033ce16f6e3cdef7705cd9702facc2059facbd6d1cbca5f9173c9ad816cc9ac6cdec93ee6dcc90dcec6c8de18bcc8a2587dc88323f1c82a4e78c7fd48dcc7abb727c753aa54c5af49adc3cb5e91c2d474bfc1645d2cc016ba9bbe769f18bd541193bd4fdec7baf2a1aeba53eca2ba2b822db96ac126b8db3bf4b83b37d1b7f96484b7794bf6b739d01ab6e02c80b5f8321ab3aa32ebb35ff266b2c52d47b275c1e6b1838f47afe37ca7adf473f8ada97aa9abb1a6e8ab2b8525aac32e09aabb0592a99d0106a9536d8da8fa3d0ba837e8f9a7de7870a768b603a70cc526a5157678a4ae5f18a4a77657
  | 7, 6 => 0xff257e59fdf4a2a0fddc089cfc4e4806fbadfa39fba0a51cf78cfa2ef4643038f452118af3e15271f29bf981f26d989ff179c596f05ab396ef96d1c2ee9b0dd6ee82c328ee18b783ecf9a39fec58a0dbeb406b8fea5d0618e9e3dfc4e7c6b1e2e72b167be7125d9fe4386609e3cc9162e3963e6ddffd34dddf1c1212de9c7c68de7c5035ddae2572dc9a6785dc5b1b28db3264eddb27b5cbd7c1c93cd45050ea
  | 8, 0 => 0xf9554771f56a71faee12c54dc708d5a6c43bc065bc1d1430ba47a138b40748eeb03b1c5fa4234630a0e1879569904ec95df820a75d017f515b40b6ca4e31041e481af57146d957713ef2c9303ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3004020000000000c11010000030080200
  | 5, 0 => 0x2048020100000000000030000020081201000005010520a000005010520a00000501052070000021484201000000008010000000504842010000053484201000002148420100000100412010000021085201000000004010000000000000010000030040200000000000000400000000000090000021085201000000000000800000000000080000020480201000005010520700000400c920600000100c0206000000000000500000324c820400000324c82030000000080100000000004010200000000c11010000010041201
  | 5, 1 => 0xb0000021085201000000000000100000410c9206000005010520700000324c820400000324c82060000021085201000000008010400000324c8206000000004010000000000c0104000005010520700000100c020600000500c920a00000000c1101000005010520700000324c820600000400c920600000000000070000053081202000005148020100000000c1101000002008120100000214842010000000080104000000000000c000000000000b
  | 6, 0 => 0x50085207000000000e103000000004110100000000c1101000000000a10300000500c9207000000000000d000005000620a000000000000a000000000000900000000801010000021484202000005010520700000000000000000000084102000000000000a00000000401020000000000005000000000000000000320c020a000005348020a000000000a101000005000e2070000052440207000000008010000000000c010a00000314c4202000002148420100000000000050000020480201000000180a20a00000058c8207
  | 6, 1 => 0x7000003208020a00000414c820a000000000000d000000180a207000000000210a00000310c0202000000000000700000000801030000000000000000000180a207000000080e20200000000021070000000105107000000000210a000000000000b0000000806207000000000000000000500c5207000005200620200000324c820200000000000000000000000002000000000210100000520c52020000000000009000000000e10a00000524c02020000021484207000005340a20a00000414c92070000000000003
  | 6, 2 => 0x610700000000c1101000005148020700000000c810a00000524c420a0000053041207000005148020a00000000000020000021484207000002148420200000500062020000000085101000002148420200000214842070000050006207000000008410a000000004010a000000000000100000320c0202000000180e20a000005340a207000000000a10a000004140620700000000841070000000040107000000000000c000000000000100000414062070000000806202000000180a20200000414c02070000000041101
  | 6, 3 => 0x5348520a000000000a1030000000000007000000000000b0000041402207000000000000800000314c42020000000806207000005148020a000000000a10a000000000210700000000c1101000000080a2070000000000005000000000000b00000500062070000000002101000000000000500000514c820a000000080a20a00000414c82070000041480207000000000a10300000000c810300000000c810300000314c42070000000084107000000588520a000000000000b00000500c920700000314c420a000004140a20a
  | 6, 4 => 0xb00000310c020700000504842010000000006102000000000a101000000000000300000314c4207000000280e20a000000000000500000000021070000050105207000000000000800000324c820a000000000e10a0000050006202000000000000b000000000000d000004140e20a0000052440207000000000a1070000053484201000005010520700000000c510a0000000040101000005308020a000000000e10a000000280e20a000000000610a000000180e20700000324c8207000004140a207000005000a20a
  | 6, 5 => 0x2148420700000000401020000000000005000002148420a00000000000070000000000007000000000000a00000058c92070000000000009000005000a20200000324c820a000002148420100000000c1101000000000000d0000000000001000000000e103000005000a207000005140e20a00000514c020a00000000c1101000000000610100000000c81030000000006107000000000000b00000000841070000021484207000004140220a00000500c520a0000000040107000004140e20700000000c110100000000c8103
  | 6, 6 => 0xd000000000000b000000010510a000004140e207000000000a101000005000a2070000050105207000000000000a00000000c010a000005348020a000000280e202000000000000500000000061020000052041207000000588020a000000000000b0000041402207000000280e207000005240e20a0000000002103000000000000a000005010520a00000500c520a00000501052070000000041101000000080a20700000000c1101000000000000d000000000000a00000000c0100000000000000d00000544c8207
  | 6, 7 => 0x180a20200000514c0207000000010510700000500c520700000000061070000000000009000000000000100000501052070000000000009000000000000b000005300a20a0000050105207000000000a1070000000006107000000000e1070000000000001000005240e20700000324c8207000000000000a000000000a1020000000000005000000000000500000324c8202000000000000700000520c120700000514c02020000000000001000000004110100000500c5202000000000e10700000514c0207000005000e207
  | 6, 8 => 0x4010300000000c51070000000006102000005000a20a000000008010100000000000090000000040100000000000e10a00000000000010000050105207000005240e20200000524c420a000000000210300000414c920a000000000000d000000008110100000000c110100000324c8202000000000a103000005008520a00000500c920200000104402010000051081207000002148420200000000841010000000000005000000080620a000005140a2070000000000009000000000000700000000c510a00000058c820a
  | 6, 9 => 0x610a00000500c520700000414c020a00000524c4202000005308020a000000080a20a000000010510700000000c8106000000000000100000058c020700000000c01030000051480207000000000e10700000324c820700000310c020700000000c0107000000000a107000000000000100000515002070000000000001000000000000200000314c420a000000000000800000500c520200000414c020a00000008062070000000806207000000000000200000514c820a0000021484202000005308520a0000000006101
  | 6, 10 => 0x5308020200000204802010000000000007000000000a101000002148420700000514c8207000000080a20700000000401010000000081101000000000a10200000324c8207000000000000a0000021080207000000000000b000000000e10a000002148420a000002108020a00000514c020200000514c82020000041480207000000000210300000324c820a00000514c820700000324c82070000000000002000000000000b0000021484207000004140220a000000000000a00000000c110100000500c920a0000000006107
  | 6, 11 => 0x5000620a0000021484202000002148420700000500c520a000004140620a0000021484207000000000000c00000500c920a0000000000000000000180a20a00000000c810a0000000000007000000180a202000000010510700000414062070000050105207000000280e202000000000a107000000000a10a000000180a207000000000000b000005200620a00000324c820a00000324c82020000021484207000005240e20a000000000210700000324c82070000000000001000000000000d00000000411010000041402207
  | 6, 12 => 0xc910a00000500c920700000414c020a0000000002101000004140a20a000000000000c00000414c8207000005308520a00000414c820a00000314c4207000000000000d000000000610200000000000030000000002102000004140a207000005240e207000000000a10700000000c110100000414c820a000000000000a000000000000500000500c9202000000000a10a000004140620a000000080e20700000501052070000000041107000000000000a000005240e2020000000000007000005344020a0000000006107
  | 6, 13 => 0x5200620a00000324c820200000501052070000000000005000000004010700000500c920200000000401020000000002107000000280e20a0000000006103000000000000b00000000c510700000000c1101000005340a207000000008410100000058c920a000002108020a000000280e20700000414c8207000005000a20a00000500c9207000005010520a00000500c920a00000000021030000000000002000004140a20a00000000c810600000001051070000000085101000000000a10700000500062070000000806202
  | 6, 14 => 0x210200000500c9207000005010520a0000000000003
  | 7, 0 => 0x10000000000000000000000000d00000000c5107000000000610200000000c8102000000000000d000000000e1020000000000009000000000a10700000000c410700000000401020000000006107000000000a107000000000000d0000000002101000000000e102000000000000000000000c0107000000000000c00000000c41020000000000003000000000610700000000c8102000000000e10700000000c910a00000000c4107000000000000d0000000000001000000000a10100000000061070000000006107
  | 7, 1 => 0x84102000000000a10700000000000010000000040102000000000e107000000000210700000000000010000000000007000000008410100000000c4102000000004010100000000000010000000006107000000000a1070000000000001000000000210200000000c4107000000000000500000000c01020000000002101000000000a1020000000006102000000008010100000000841070000000040107000000010510700000000061020000000000003000000000610100000000c010a000000000e107000000000a102
  | 7, 2 => 0x6101000000000000700000000c91020000000000008000000000e107000000008410a0000000105107000000004010a00000000841020000000084107000000008010700000000000050000000040107000000000a107000000000a101000000000000300000000c810200000000000090000000041101000000000a107000000000000c00000000c4107000000000000d000000000210a00000000851070000000040107000000000e102000000000a1010000000002107000000000a10a00000000c4102000000000a102
  | 7, 3 => 0x300000000000020000000002101000000000000900000000000080000000002107000000000a107000000000a10200000000c51020000000000000000000000a107000000000210700000000c010200000000401020000000000000000000000a102000000000a107000000000e10700000000000010000000000002000000000a1020000000002107000000000000c000000008410700000000c11010000000040107000000000e102000000000000c0000000084107000000000a107000000000000700000000c4107
  | 7, 4 => 0xa107000000000e10700000000061070000000000003000000000000a000000000000900000000000090000000000009000000000e10a00000000c4107000000000a10700000000000070000000002107000000000000a000000000610700000000811010000000040107000000000000b0000000084102000000000000b00000000c91020000000040102000000008410700000000c010200000000061020000000040107000000000a1020000000084107000000000000000000000401070000000105107000000000e107
  | 7, 5 => 0xa10a0000000006107000000000a10700000000c810a000000000000100000000c4102000000000000000000000000070000000000001000000000000100000000c410a000000000000c000000000000000000000c810700000000c9107000000000000900000000000070000000006107000000000000300000000061020000000000009000000000e107000000000a10200000000c510200000000c41070000000000000000000000610a000000000000000000000061020000000002102000000000610a000000000e102
  | 7, 6 => 0xe107000000000a10700000000c0107000000000a10a00000000841010000000000007000000000e10200000000c8107000000000e1020000000000001000000010510700000000c910700000000000010000000000002000000000210200000000c4107000000000000200000000000050000000000007000000000a107000000000000200000000c01020000000000001000000000610200000000c910a00000000c810200000000c410200000000c4107000000000000100000000c91070000000006107000000000e107
  | 7, 7 => 0x61020000000000007000000008010100000000c4107000000010510a000000000000b00000000c510700000000c4102000000000e10700000000c9102000000000e1020000000000000000000008410200000000401020000000040101000000000000700000000c91070000000084107000000000000b00000000c010700000000021010000000006107000000000a10100000000061020000000002102000000010510a0000000006102000000000a1020000000006101000000000610700000000c010a000000000a101
  | 7, 8 => 0x2101000000000210700000000c1101000000000e10a000000008010700000000021020000000006101000000000a107000000000a1020000000006107000000000a1020000000000001000000004010200000000841070000000040107000000000000d00000000c410200000000c5102000000000000500000000000010000000002102000000000000000000000c010200000000c510a00000000000010000000002107000000004010100000000c810700000000c01070000000000000000000000a10700000000c8102
  | 7, 9 => 0xe10200000000c81070000000040107000000000a1070000000040102000000004010a0000000000003000000000000900000000c81020000000006107000000000210700000000841020000000006107000000008410100000000c510200000000401070000000000001000000000610a0000000000007000000000000100000000851070000000006107000000000a102000000000000000000000000000000000000002000000000210700000000021010000000040107000000000a10200000000061020000000040102
  | 7, 10 => 0xc01070000000000001000000000a107000000000a10700000000c810700000000c91020000000000007000000010510a0000000006107000000010510700000000000000000000002101000000000a10a0000000000007000000000a107000000008010700000000061020000000000001000000000610200000000c810700000000c11010000000006107000000000a10200000000061020000000006107000000000000000000000061020000000006107000000000610200000000c810a00000001051070000000000000
  | 7, 11 => 0x10000000000005000000004010a000000008510200000000c5107000000000a1020000000002102000000000000700000000401020000000105107000000008510a000000010510700000000c0102000000000000300000000c510a00000000401070000000105107000000000a1020000000085101000000000a10100000000c5107000000000a10700000000000090000000000000000000000000a0000000002107000000000000000000000c510200000000c91020000000006102000000010510700000000c8102
  | 7, 12 => 0x40107000000000000200000000000020000000006102000000004010200000000c910700000001051070000000006107000000000610a000000000210700000000061020000000000000000000000210200000000000010000000000001000000000e107000000000610700000000c4102000000000210100000000000050000000002107000000000000d00000000c510200000000c4102000000000000200000000c0102000000000000300000000000000000000000001000000000a102000000000e1020000000040102
  | 7, 13 => 0x40102000000000610200000000c810700000000c91070000000006102000000000000200000000401070000000000001
  | 8, 0 => 0x2000000000000a00000000000070000000000007000000000000200000000000070000000000001000000000000700000000000020000000000002000000000000700000000000070000000000002000000000000700000000000070000000000007000000000000a000000000000700000000000020000000000001000000000000700000000000020000000000001000000000000700000000000020000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_204 roots_204 5 s ws hint
  | 1 => checkCutEntry dom_221 roots_221 7 s ws hint
  | 2 => checkCutEntry dom_228 roots_228 8 s ws hint
  | 3 => checkCutEntry dom_229 roots_229 7 s ws hint
  | 4 => checkCutEntry dom_219 roots_219 6 s ws hint
  | 5 => checkCutEntry dom_223 roots_223 5 s ws hint
  | 6 => checkCutEntry dom_216 roots_216 7 s ws hint
  | 7 => checkCutEntry dom_231 roots_231 8 s ws hint
  | 8 => checkCutEntry dom_227 roots_227 5 s ws hint
  | 9 => checkCutEntry dom_222 roots_222 5 s ws hint
  | 10 => checkCutEntry dom_230 roots_230 8 s ws hint
  | 11 => checkCutEntry dom_224 roots_224 5 s ws hint
  | 12 => checkCutEntry dom_225 roots_225 5 s ws hint
  | 13 => checkCutEntry dom_226 roots_226 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_232 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_204 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_221 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_228 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_229 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_219 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_223 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_216 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_231 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_227 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_222 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_230 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_224 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_225 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_226 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_232 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_232 == dom_232) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_232 goalM u ys) : RunD dom_232 goalM u (ori ys) := pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_232 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z_0 : ∀ i, 0 ≤ i → i < 0 → (Z 0) i = true := by omega
private theorem z_1 : ∀ i, 0 ≤ i → i < 0 → (Z 1) i = true := by omega
private theorem z_2 : ∀ i, 0 ≤ i → i < 0 → (Z 2) i = true := by omega
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_3_0 : ∀ i, 0 ≤ i → i < 5 → (Z 3) i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
private theorem z_3 : ∀ i, 0 ≤ i → i < 5 → (Z 3) i = true := z_3_0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_0 : ∀ i, 0 ≤ i → i < 16 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_4_16 : ∀ i, 16 ≤ i → i < 22 → (Z 4) i = true := span_ok (by decide +kernel : span (Z 4) 6 16 = true)
private theorem z_4 : ∀ i, 0 ≤ i → i < 22 → (Z 4) i = true := (range_split z_4_0 z_4_16)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_0 : ∀ i, 0 ≤ i → i < 16 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_16 : ∀ i, 16 ≤ i → i < 32 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_5_32 : ∀ i, 32 ≤ i → i < 37 → (Z 5) i = true := span_ok (by decide +kernel : span (Z 5) 5 32 = true)
private theorem z_5 : ∀ i, 0 ≤ i → i < 37 → (Z 5) i = true := (range_split z_5_0 (range_split z_5_16 z_5_32))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_0 : ∀ i, 0 ≤ i → i < 16 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_16 : ∀ i, 16 ≤ i → i < 32 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_32 : ∀ i, 32 ≤ i → i < 48 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_48 : ∀ i, 48 ≤ i → i < 64 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_6_64 : ∀ i, 64 ≤ i → i < 66 → (Z 6) i = true := span_ok (by decide +kernel : span (Z 6) 2 64 = true)
private theorem z_6 : ∀ i, 0 ≤ i → i < 66 → (Z 6) i = true := (range_split (range_split z_6_0 z_6_16) (range_split z_6_32 (range_split z_6_48 z_6_64)))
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
private theorem z_7_80 : ∀ i, 80 ≤ i → i < 86 → (Z 7) i = true := span_ok (by decide +kernel : span (Z 7) 6 80 = true)
private theorem z_7 : ∀ i, 0 ≤ i → i < 86 → (Z 7) i = true := (range_split (range_split z_7_0 (range_split z_7_16 z_7_32)) (range_split z_7_48 (range_split z_7_64 z_7_80)))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem z_8_0 : ∀ i, 0 ≤ i → i < 12 → (Z 8) i = true := span_ok (by decide +kernel : span (Z 8) 12 0 = true)
private theorem z_8 : ∀ i, 0 ≤ i → i < 12 → (Z 8) i = true := z_8_0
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
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 14]⟩], 15⟩
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909020475712137344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
theorem hT_top : ∀ r : Fin 64, goal_232.testBit r.val = (16909020475712137344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909020475712137344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (16909020475712137344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_232 10 hT_top (by unfold IsConst; decide) low_232
end PEqualNP.Outside.V_meta_77615__k10_aux
theorem PEqualNP.Outside.V_meta_77615__k10 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909020475712137344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
   ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909020475712137344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_77615__k10_aux.upper, PEqualNP.Outside.V_meta_77615__k10_aux.lower⟩
