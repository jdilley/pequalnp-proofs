import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2915_aux

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Literal (n : ℕ) := Fin n × Bool

def fits {n} (w : Word n) (S : Finset (Literal n)) : Prop := ∀ v ∈ S, w v.1 = v.2

def full {n} (w : Word n) : Finset (Literal n) := Finset.univ.filter (fun v => w v.1 = v.2)

theorem fits_full {n} (w : Word n) : fits w (full w) := by
  intro v hv
  exact (Finset.mem_filter.mp hv).2

def WallOK (kind : Fin 4) (d : ℤ) : Prop :=
  if kind=0 then d.natAbs≤1 else if kind=1 then d.natAbs=1 else if kind=2 then d=1 else d=0

def Links {N q : ℕ} (a b : Fin q → Fin N) (kind : Fin q → Fin 4) (x y : Fin N) : Prop :=
  ∃ e, kind e ≠ 0 ∧ ((a e=x ∧ b e=y) ∨ (a e=y ∧ b e=x))

structure Network (n r N q : ℕ) where
  source : Fin N
  port : Literal n → Fin N
  tail : Fin q → Fin N
  head : Fin q → Fin N
  kind : Fin q → Fin 4
  group : Fin N → Fin (r+1)
  inj : Function.Injective port
  offSource : ∀ i, port i ≠ source
  sourceGroup : group source=0
  portGroup : ∀ i, group (port i)=0
  components : ∀ x y, Relation.ReflTransGen (Links tail head kind) x y ↔ group x=group y

namespace Network

variable {n r N q : ℕ}

def diff (G : Network n r N q) (h : Fin N → ℤ) (e : Fin q) : ℤ :=
  h (G.head e)-h (G.tail e)

def cost (G : Network n r N q) (toll : Fin q → ℤ → ℕ) (h : Fin N → ℤ) : ℕ :=
  ∑ e : Fin q, toll e (G.diff h e)

structure Fit (G : Network n r N q) (S : Finset (Literal n)) (h : Fin N → ℤ) : Prop where
  anchor : h G.source=0
  ports : ∀ i, h (G.port i)=(if i∈S then 2 else 0)
  range : ∀ x, -(2:ℤ)≤h x ∧ h x≤2
  walls : ∀ e, WallOK (G.kind e) (G.diff h e)

end Network

def riseStep (u v : Fin 3) : ℤ := if (u.val+1) % 3=v.val then 1 else -1

def Winding (f : ℕ→Fin 3) (z : ℤ) : Prop :=
  f 0=0 ∧ f 12=0 ∧ (∀ t<12, f t≠f (t+1)) ∧
    (∑ t ∈ Finset.range 12, riseStep (f t) (f (t+1)))=6*z

private def word (k : Fin 5) (t : ℕ) : Fin 3 :=
  Fin.ofNat 3 (if t≤3*k.val then t else 6*k.val+36-t)

private theorem word_ok : ∀ k : Fin 5,
    word k 0=0 ∧ word k 12=0 ∧
    (∀ t : Fin 12, word k t.val≠word k (t.val+1)) ∧
    (∑ t ∈ Finset.range 12, riseStep (word k t) (word k (t+1)))=6*((k.val:ℤ)-2) := by
  decide +kernel

theorem winding_iff (z : ℤ) : (∃ f, Winding f z) ↔ -(2:ℤ)≤z ∧ z≤2 := by
  constructor
  · rintro ⟨f,_,_,_,sum⟩
    have unit (t : ℕ) : -(1:ℤ)≤riseStep (f t) (f (t+1)) ∧ riseStep (f t) (f (t+1))≤1 := by
      unfold riseStep
      split <;> norm_num
    have lo := Finset.sum_le_sum (s:=Finset.range 12) (fun t _ => (unit t).1)
    have hi := Finset.sum_le_sum (s:=Finset.range 12) (fun t _ => (unit t).2)
    rw [sum] at lo hi
    norm_num at lo hi
    omega
  · intro ⟨lo,hi⟩
    let k : Fin 5 := ⟨(z+2).toNat,by omega⟩
    have value : (k.val:ℤ)-2=z := by dsimp [k]; omega
    obtain ⟨s,t,proper,total⟩ := word_ok k
    exact ⟨word k,s,t,fun u hu => proper ⟨u,hu⟩,value ▸ total⟩

namespace Network

variable {n r N q : ℕ}

def Draw (G : Network n r N q) (toll : Fin q→ℤ→ℕ) (S : Finset (Literal n)) (B : ℕ) : Prop :=
  ∃ (h : Fin N→ℤ) (f : Fin N→ℕ→Fin 3) (mid : Fin q→Fin 3),
    h G.source=0 ∧ (∀ i, h (G.port i)=(if i∈S then 2 else 0)) ∧
    (∀ v, Winding (f v) (h v)) ∧
    (∀ e, mid e≠f (G.tail e) 12 ∧ mid e≠f (G.head e) 12 ∧
      WallOK (G.kind e) (G.diff h e)) ∧ G.cost toll h≤B

theorem draw_iff (G : Network n r N q) (toll : Fin q→ℤ→ℕ) (S : Finset (Literal n)) (B : ℕ) :
    G.Draw toll S B ↔ ∃ h, G.Fit S h ∧ G.cost toll h≤B := by
  constructor
  · rintro ⟨h,f,_mid,anchor,ports,rise,walls,cost⟩
    exact ⟨h,⟨anchor,ports,fun v => (winding_iff _).mp ⟨f v,rise v⟩,
      fun e => (walls e).2.2⟩,cost⟩
  · rintro ⟨h,fit,cost⟩
    have glyphs (v : Fin N) := (winding_iff _).mpr (fit.range v)
    choose f wf using glyphs
    refine ⟨h,f,fun _ => 1,fit.anchor,fit.ports,wf,?_,cost⟩
    intro e
    refine ⟨?_,?_,fit.walls e⟩
    · rw [(wf (G.tail e)).2.1]
      change (1 : Fin 3)≠0
      decide
    · rw [(wf (G.head e)).2.1]
      change (1 : Fin 3)≠0
      decide

end Network

theorem wall_range {kind : Fin 4} {d : ℤ} (ok : WallOK kind d) : (-1:ℤ)≤d ∧ d≤1 := by
  unfold WallOK at ok
  split_ifs at ok <;> omega

theorem wall_parity {kind : Fin 4} {d e : ℤ} (nonzero : kind≠0)
    (left : WallOK kind d) (right : WallOK kind e) : (d-e) % 2=0 := by
  by_cases one : kind=1
  · simp only [WallOK,ite_eq_right nonzero,ite_eq_left one] at left right
    omega
  · by_cases two : kind=2
    · simp only [WallOK,ite_eq_right nonzero,ite_eq_right one,ite_eq_left two] at left right
      omega
    · simp only [WallOK,ite_eq_right nonzero,ite_eq_right one,ite_eq_right two] at left right
      omega

namespace Network

variable {n r N q : ℕ} (G : Network n r N q)

def SameParity (h k : Fin N → ℤ) : Prop := ∀ x, (h x-k x) % 2=0

private theorem parity_eq_of_link {S T : Finset (Literal n)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) {x y : Fin N}
    (link : Links G.tail G.head G.kind x y) : (h x-k x) % 2 = (h y-k y) % 2 := by
  obtain ⟨e,positive,endpoints⟩ := link
  have even := wall_parity positive (hf.walls e) (kf.walls e)
  dsimp [diff] at even
  rcases endpoints with ⟨first,second⟩ | ⟨first,second⟩ <;>
    rw [first,second] at even <;> omega

theorem parity_eq_of_group {S T : Finset (Literal n)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) {x y : Fin N}
    (same : G.group x=G.group y) : (h x-k x) % 2 = (h y-k y) % 2 := by
  have path := (G.components x y).mpr same
  clear same
  induction path with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (G.parity_eq_of_link hf kf edge)

noncomputable def representative (j : Fin r) : Fin N := by
  classical
  exact if p : ∃ x, G.group x=j.succ then Classical.choose p else G.source

theorem representative_group (j : Fin r) (live : ∃ x, G.group x=j.succ) :
    G.group (G.representative j)=j.succ := by
  unfold representative
  rw [dite_eq_left live]
  exact Classical.choose_spec live

noncomputable def mode (h : Fin N→ℤ) (j : Fin r) : Bool :=
  decide (h (G.representative j) % 2=1)

theorem sameParity_of_mode {S T : Finset (Literal n)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) (equal : G.mode h=G.mode k) : SameParity h k := by
  intro x
  have groupProof (g : Fin (r+1)) (atGroup : G.group x=g) : (h x-k x) % 2=0 := by
    revert atGroup
    refine Fin.cases ?_ (fun j => ?_) g
    · intro atZero
      have h := G.parity_eq_of_group hf kf (atZero.trans G.sourceGroup.symm)
      simpa only [hf.anchor,kf.anchor,sub_self,Int.zero_emod] using h
    · intro atGroup
      have eq := G.parity_eq_of_group hf kf
        (atGroup.trans (G.representative_group j ⟨x,atGroup⟩).symm)
      rw [eq]
      let y := G.representative j
      have bits := congrFun equal j
      change decide (h y % 2=1)=decide (k y % 2=1) at bits
      change (h y-k y) % 2=0
      by_cases hit : h y % 2=1
      · have hit' : k y % 2=1 := of_decide_eq_true (bits.symm.trans (decide_eq_true hit))
        omega
      · have hit' : k y % 2≠1 := fun p => hit (of_decide_eq_true (bits.trans (decide_eq_true p)))
        omega
  exact groupProof (G.group x) rfl

private theorem wall_order {S T : Finset (Literal n)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) (even : SameParity h k) (e : Fin q) :
    (h (G.tail e)≤k (G.tail e) ∧ h (G.head e)≤k (G.head e)) ∨
      (k (G.tail e)≤h (G.tail e) ∧ k (G.head e)≤h (G.head e)) := by
  have prev := even (G.tail e)
  have next := even (G.head e)
  have left := wall_range (hf.walls e)
  have right := wall_range (kf.walls e)
  dsimp [diff] at left right
  omega

def meetHeight (h k : Fin N→ℤ) (x : Fin N) : ℤ := min (h x) (k x)
def joinHeight (h k : Fin N→ℤ) (x : Fin N) : ℤ := max (h x) (k x)

private theorem wall_reorder {S T : Finset (Literal n)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) (even : SameParity h k) (e : Fin q) :
    (G.diff (meetHeight h k) e=G.diff h e ∧ G.diff (joinHeight h k) e=G.diff k e) ∨
      (G.diff (meetHeight h k) e=G.diff k e ∧ G.diff (joinHeight h k) e=G.diff h e) := by
  rcases G.wall_order hf kf even e with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl (by simp only [diff,meetHeight,joinHeight,min_eq_left a,min_eq_left b,max_eq_right a,max_eq_right b, and_self])
  · exact Or.inr (by simp only [diff,meetHeight,joinHeight,min_eq_right a,min_eq_right b,max_eq_left a,max_eq_left b, and_self])

theorem meet_join_fit {S T : Finset (Literal n)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) (even : SameParity h k) :
    G.Fit (S∩T) (meetHeight h k) ∧ G.Fit (S∪T) (joinHeight h k) := by
  constructor
  · refine ⟨by simp [meetHeight,hf.anchor,kf.anchor],?_,?_,?_⟩
    · intro i
      by_cases s : i∈S <;> by_cases t : i∈T <;> simp [meetHeight,hf.ports,kf.ports,s,t]
    · intro x
      exact ⟨le_min (hf.range x).1 (kf.range x).1,(min_le_left ..).trans (hf.range x).2⟩
    · intro e
      rcases G.wall_reorder hf kf even e with ⟨equation,_⟩ | ⟨equation,_⟩
      · rw [equation]; exact hf.walls e
      · rw [equation]; exact kf.walls e
  · refine ⟨by simp [joinHeight,hf.anchor,kf.anchor],?_,?_,?_⟩
    · intro i
      by_cases s : i∈S <;> by_cases t : i∈T <;> simp [joinHeight,hf.ports,kf.ports,s,t]
    · intro x
      exact ⟨(hf.range x).1.trans (le_max_left ..),max_le (hf.range x).2 (kf.range x).2⟩
    · intro e
      rcases G.wall_reorder hf kf even e with ⟨_,equation⟩ | ⟨_,equation⟩
      · rw [equation]; exact kf.walls e
      · rw [equation]; exact hf.walls e

theorem meet_join_cost {S T : Finset (Literal n)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) (even : SameParity h k) (toll : Fin q→ℤ→ℕ) :
    G.cost toll (meetHeight h k) + G.cost toll (joinHeight h k) = G.cost toll h + G.cost toll k := by
  unfold cost
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rcases G.wall_reorder hf kf even e with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]
  · rw [a,b,Nat.add_comm]

end Network

namespace K2768
abbrev Word (r : ℕ) := Fin r → Bool
abbrev Terminal (r : ℕ) := Word r × Bool
inductive Node (r : ℕ)
  | s | one
  | hub (j : Fin r) (flip : Bool)
  | line (w : Word r) (i : Fin (r+1))
  | mid (w : Word r) (j : Fin r)
  | last (w : Word r)
  deriving DecidableEq, Fintype
inductive Edge (r : ℕ)
  | anchor
  | axes (j : Fin r)
  | lineWire (w : Word r) (i : Fin (r+1))
  | midWire (w : Word r) (j : Fin r)
  | left (w : Word r) (j : Fin r)
  | right (w : Word r) (j : Fin r)
  | lastWire (w : Word r)
  deriving DecidableEq, Fintype
variable {r : ℕ}
def ends : Edge r → Node r × Node r
  | .anchor => (.s,.one)
  | .axes j => (.hub j false,.hub j true)
  | .lineWire w i => (.one,.line w i)
  | .midWire w j => (.hub j (!(w j)),.mid w j)
  | .left w j => (.line w j.castSucc,.mid w j)
  | .right w j => (.mid w j,.line w j.succ)
  | .lastWire w => (.line w (Fin.last r),.last w)
def code : Edge r → Fin 4
  | .anchor => 2
  | .axes _ | .lineWire _ _ | .midWire _ _ => 1
  | .left _ _ | .right _ _ => 0
  | .lastWire _ => 3
def group : Node r → Fin (r+1)
  | .hub j _ | .mid _ j => j.succ
  | _ => 0
def port (i : Terminal r) : Node r :=
  if i.2 then .last i.1 else .line i.1 0
def seed (j : Fin r) : Node r := .hub j false
def Bit (b : Bool) : ℤ := if b then 1 else 0
def VBit (b : Bool) : ℤ := if b then 2 else 0
def EdgeOK (h : Node r → ℤ) (e : Edge r) : Prop :=
  let d := h (ends e).2 - h (ends e).1
  if code e = 0 then d.natAbs ≤ 1 else if code e = 1 then d.natAbs = 1
  else if code e = 2 then d = 1 else d = 0
end K2768

namespace K2768
variable {r : ℕ}
def Link (a b : Node r) : Prop :=
  ∃ e : Edge r, code e ≠ 0 ∧
    ((ends e).1=a ∧ (ends e).2=b ∨ (ends e).1=b ∧ (ends e).2=a)
abbrev Reach (a b : Node r) := Relation.ReflTransGen Link a b
theorem link_symm {a b : Node r} (h : Link a b) : Link b a := by
  obtain ⟨e,hc,h⟩ := h
  exact ⟨e,hc,h.symm⟩
theorem reach_symm {a b : Node r} (h : Reach a b) : Reach b a := by
  induction h with
  | refl => exact .refl
  | tail _ ht ih => exact .head (link_symm ht) ih
theorem hardBack (e : Edge r) (hc : code e ≠ 0) : Reach (ends e).2 (ends e).1 :=
  .single ⟨e,hc,Or.inr ⟨rfl,rfl⟩⟩
def root (i : Fin (r+1)) : Node r := Fin.cases .s (fun j => .hub j false) i
theorem hubReach (j : Fin r) (p : Bool) : Reach (.hub j p) (.hub j false) := by
  cases p
  · exact .refl
  · exact hardBack (.axes j) (by norm_num [code])
theorem lineReach (w : Word r) (i : Fin (r+1)) : Reach (.line w i) .s :=
  (hardBack (.lineWire w i) (by norm_num [code])).trans (hardBack .anchor (by norm_num [code]))
theorem toRoot (a : Node r) : Reach a (root (group a)) := by
  cases a with
  | s => exact .refl
  | one => exact hardBack .anchor (by norm_num [code])
  | hub j p => simpa only [ends,group,root,Fin.cases_succ] using hubReach j p
  | line w i => exact lineReach w i
  | mid w j =>
    simpa only [ends,group,root,Fin.cases_succ] using
      (hardBack (.midWire w j) (by norm_num [code])).trans (hubReach j (!(w j)))
  | last w => exact (hardBack (.lastWire w) (by norm_num [code])).trans (lineReach w _)

theorem reach_iff_group (a b : Node r) : Reach a b ↔ group a = group b := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ he ih =>
      apply ih.trans
      obtain ⟨e,hc,hf|hb⟩ := he
      · obtain ⟨rfl,rfl⟩ := hf
        cases e <;> simp [code,ends,group] at *
      · obtain ⟨rfl,rfl⟩ := hb
        cases e <;> simp [code,ends,group] at *
  · intro h
    have ha := toRoot a
    rw [h] at ha
    exact ha.trans (reach_symm (toRoot b))

theorem sizes (r : ℕ) :
    Fintype.card (Node r) ≤ 16*(r+1)*(2^r+1) ∧
      Fintype.card (Edge r) ≤ 16*(r+1)*(2^r+1) := by
  rw [←Fintype.card_congr (Node.proxyTypeEquiv r),←Fintype.card_congr (Edge.proxyTypeEquiv r)]
  simp [Word]
  constructor <;> nlinarith only [Nat.zero_le (2^r),Nat.zero_le (r*2^r),Nat.zero_le r]

end K2768

namespace K2768
variable {r : ℕ}
noncomputable def lev (g w : Word r) (x : Terminal r → Bool) (i : Fin (r+1)) : ℤ := by
  classical
  exact if ∃ j : Fin r, j.val < i.val ∧ g j ≠ w j then VBit (x (w,true)) else VBit (x (w,false))
noncomputable def heights (g : Word r) (x : Terminal r → Bool) : Node r → ℤ
  | .s => 0
  | .one => 1
  | .hub j flip => Bit (if flip then !(g j) else g j)
  | .line w i => lev g w x i
  | .mid w j => if g j = w j then lev g w x j.castSucc else 1
  | .last w => VBit (x (w,true))

theorem lev_values (g w : Word r) (x : Terminal r → Bool) (i : Fin (r+1)) :
    lev g w x i = 0 ∨ lev g w x i = 2 := by
  unfold lev VBit
  split <;> split <;> simp
theorem lev_unchanged {g w : Word r} (x : Terminal r → Bool) (j : Fin r)
    (h : g j = w j) : lev g w x j.succ = lev g w x j.castSucc := by
  classical
  unfold lev
  have hiff : (∃ k : Fin r, k.val < j.succ.val ∧ g k ≠ w k) ↔
      ∃ k : Fin r, k.val < j.castSucc.val ∧ g k ≠ w k := by
    constructor
    · rintro ⟨k,hk,hd⟩
      refine ⟨k,?_,hd⟩
      have hne : k.val ≠ j.val := fun he => hd ((Fin.ext he) ▸ h)
      simp only [Fin.val_succ,Fin.val_castSucc] at *
      omega
    · rintro ⟨k,hk,hd⟩
      exact ⟨k, by simpa using Nat.lt_succ_of_lt hk, hd⟩
  simp only [hiff]

theorem lev_last (g w : Word r) (x : Terminal r → Bool) (hx : x (g,false)=x (g,true)) :
    lev g w x (Fin.last r) = VBit (x (w,true)) := by
  classical
  by_cases h : g=w
  · subst w
    simp [lev,hx]
  · have hd : ∃ j, g j ≠ w j := by simpa only [Function.ne_iff] using h
    obtain ⟨j,hj⟩ := hd
    exact ite_eq_left ⟨j,j.isLt,hj⟩

theorem core_build (g : Word r) (x : Terminal r → Bool) (hx : x (g,false)=x (g,true)) :
    (heights g x .s = 0 ∧ (∀ a, heights g x a = 0 ∨ heights g x a = 1 ∨ heights g x a = 2) ∧
    (∀ i, heights g x (port i) = VBit (x i)) ∧ (∀ j, heights g x (seed j) % 2 = Bit (g j)) ∧
    ∀ e, EdgeOK (heights g x) e) := by
  classical
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro a
    cases a with
    | s => exact Or.inl rfl
    | one => exact Or.inr (Or.inl rfl)
    | hub j f => cases f <;> cases h : g j <;> simp [heights,Bit,h]
    | line w i => exact (lev_values g w x i).imp_right Or.inr
    | mid w j => simp only [heights]; split
                 · exact (lev_values g w x j.castSucc).imp_right Or.inr
                 · simp
    | last w => cases h : x (w,true) <;> simp [heights,VBit,h]
  · rintro ⟨w,b⟩
    cases b <;> simp [port,heights,lev]
  · intro j
    cases h : g j <;> simp [seed,heights,Bit,h]
  · intro e
    cases e with
    | anchor => simp [EdgeOK,code,ends,heights]
    | axes j => cases h : g j <;> simp [EdgeOK,code,ends,heights,Bit,h]
    | lineWire w i =>
      rcases lev_values g w x i with h|h <;> simp [EdgeOK,code,ends,heights,h]
    | midWire w j =>
      rcases lev_values g w x j.castSucc with h|h <;> cases h1 : g j <;> cases h2 : w j <;>
        simp [EdgeOK,code,ends,heights,Bit,h,h1,h2]
    | left w j =>
      rcases lev_values g w x j.castSucc with h|h <;> by_cases h1 : g j = w j <;>
        simp [EdgeOK,code,ends,heights,h,h1]
    | right w j =>
      by_cases h1 : g j = w j
      · simp [EdgeOK,code,ends,heights,h1,lev_unchanged x j h1]
      · rcases lev_values g w x j.succ with h|h <;> simp [EdgeOK,code,ends,heights,h1,h]
    | lastWire w => simp [EdgeOK,code,ends,heights,lev_last g w x hx]

theorem core_forced {g : Word r} (h : Node r → ℤ)
    (hs : h .s = 0)
    (hg : ∀ j, h (seed j) % 2 = Bit (g j)) (he : ∀ e, EdgeOK h e) :
    h (port (g,true))=h (port (g,false)) := by
  have h1 : h .one = 1 := by
    have h' := he .anchor
    simp [EdgeOK,code,ends,hs] at h'
    exact h'
  have ev (i : Fin (r+1)) : h (.line g i)=0 ∨ h (.line g i)=2 := by
    have h' := he (.lineWire g i)
    simp [EdgeOK,code,ends,h1] at h'
    omega
  have midev (j : Fin r) : h (.mid g j) % 2 = 0 := by
    have hA := he (.axes j)
    have hM := he (.midWire g j)
    have hp' := hg j
    cases hgj : g j <;> simp [EdgeOK,code,ends,seed,Bit,hgj] at hA hM hp' <;> omega
  have consec (j : Fin r) : h (.line g j.succ) = h (.line g j.castSucc) := by
    have hL := he (.left g j)
    have hR := he (.right g j)
    simp [EdgeOK,code,ends] at hL hR
    have mid := midev j
    rcases ev j.succ with hs|hs <;> rcases ev j.castSucc with hc|hc <;> omega
  have same (i : Fin (r+1)) : h (.line g i)=h (.line g 0) :=
    Fin.induction rfl (fun j ih => (consec j).trans ih) i
  have ht := he (.lastWire g)
  simp [EdgeOK,code,ends] at ht
  change h (.last g) = h (.line g 0)
  have ha := same (Fin.last r)
  omega
end K2768

namespace Network

variable {n r N q B : ℕ} (G : Network n r N q) (toll : Fin q → ℤ → ℕ)

theorem splitFit (j : Fin r → Bool)
    (conflict : ∀ S i s, (i,s) ∈ S → (i,!s) ∈ S → ∀ h, G.Fit S h → B < G.cost toll h)
    (C : Finset (Word n)) (ne : C.Nonempty)
    (cheap : ∀ w ∈ C, ∃ h, G.Fit (full w) h ∧ G.mode h = j ∧ G.cost toll h ≤ B) :
    ∃ S h, (∀ i s, (∀ w ∈ C, w i=s) → (i,s) ∈ S) ∧ G.Fit S h ∧ G.mode h=j ∧
      G.cost toll h + C.card ≤ B+1 := by
  classical
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    obtain ⟨u,hu⟩ := ne
    by_cases same : ∀ w ∈ C, w = u
    · have eq : C = {u} := Finset.ext fun w => by
        simp only [Finset.mem_singleton]
        exact ⟨same w, fun h => h ▸ hu⟩
      obtain ⟨h,fit,mode,due⟩ := cheap u hu
      refine ⟨full u,h, fun i s h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h u hu⟩, fit,mode,?_⟩
      simpa [eq] using Nat.add_le_add_right due 1
    · push Not at same
      obtain ⟨v,hv,hdiff⟩ := same
      obtain ⟨i,hi⟩ : ∃ i, v i ≠ u i := by
        by_contra! h
        exact hdiff (funext h)
      let P (w : Word n) := w i = u i
      let L := C.filter P
      let R := C.filter (fun w => ¬ P w)
      have left := ih L (Finset.filter_ssubset.mpr ⟨v,hv,hi⟩)
        ⟨u, Finset.mem_filter.mpr ⟨hu,rfl⟩⟩
        (fun w h => cheap w (Finset.mem_filter.mp h).1)
      have right := ih R (Finset.filter_ssubset.mpr ⟨u,hu,fun h => h rfl⟩)
        ⟨v, Finset.mem_filter.mpr ⟨hv,hi⟩⟩
        (fun w h => cheap w (Finset.mem_filter.mp h).1)
      obtain ⟨X,h,hX,hfit,hm,cX⟩ := left
      obtain ⟨Y,k,hY,kfit,km,cY⟩ := right
      have hx : (i,u i) ∈ X := hX _ _ fun w hw => (Finset.mem_filter.mp hw).2
      have hy : (i, !(u i)) ∈ Y := by
        apply hY
        intro w hw
        have h : w i ≠ u i := (Finset.mem_filter.mp hw).2
        cases h₁ : w i <;> cases h₂ : u i <;> simp_all
      have even := G.sameParity_of_mode hfit kfit (hm.trans km.symm)
      obtain ⟨low,high⟩ := G.meet_join_fit hfit kfit even
      have conserve := G.meet_join_cost hfit kfit even toll
      have stay : G.mode (meetHeight h k) = j := by
        rw [←hm]
        funext i
        change decide (min (h _) (k _) % 2 = 1) = decide (h _ % 2 = 1)
        have e := even (G.representative i)
        have v : min (h (G.representative i)) (k (G.representative i)) % 2 = h (G.representative i) % 2 := by omega
        rw [v]
      have costly := conflict (X ∪ Y) i (u i) (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hy) _ high
      have counts : L.card + R.card = C.card := Finset.card_filter_add_card_filter_not P
      refine ⟨X ∩ Y,meetHeight h k, fun j s h => Finset.mem_inter.mpr ⟨hX j s (fun w hw =>
        h w (Finset.mem_filter.mp hw).1), hY j s (fun w hw => h w (Finset.mem_filter.mp hw).1)⟩, low,stay,?_⟩
      omega

theorem capacity (A : Finset (Word n))
    (recog : ∀ S, G.Draw toll S B ↔ ∃ w ∈ A, fits w S) : A.card ≤ 2^r*(B+1) := by
  classical
  let C (j : Fin r → Bool) := A.filter (fun w => ∃ h, G.Fit (full w) h ∧ G.mode h=j ∧ G.cost toll h ≤ B)
  have conflict (S : Finset (Literal n)) (i : Fin n) (s : Bool) (h₁ : (i,s) ∈ S) (h₂ : (i,!s) ∈ S)
      (h) (hf : G.Fit S h) : B < G.cost toll h := by
    by_contra! small
    obtain ⟨w,_,hw⟩ := (recog S).1 ((G.draw_iff toll S B).2 ⟨h,hf,small⟩)
    have eq : s = !s := (hw _ h₁).symm.trans (hw _ h₂)
    cases s <;> contradiction
  have bound (j) : (C j).card ≤ B+1 := by
    by_cases ne : (C j).Nonempty
    · obtain ⟨_,_,_,_,_,due⟩ := G.splitFit toll j conflict (C j) ne (fun w hw => (Finset.mem_filter.mp hw).2)
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  have cover : A ⊆ Finset.univ.biUnion C := by
    intro w hw
    obtain ⟨h,hf,due⟩ := (G.draw_iff toll _ B).1 ((recog _).2 ⟨w,hw,fits_full w⟩)
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hw,h,hf,rfl,due⟩⟩
  have h := (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => bound j))
  simpa [Fintype.card_fun] using h

end Network

namespace Bank

abbrev Addr (r : ℕ) := Fin r → Bool
abbrev Slot (B : ℕ) := Fin (B+1)
inductive Node (n r B : ℕ) where
  | root (i : Fin (r+1))
  | one
  | input (v : Literal n)
  | cell (v : Literal n) (x : K2768.Node r)
  | flag (t : Slot B)
  | bump (v : Literal n) (c : Addr r) (t : Slot B)
  deriving DecidableEq, Fintype

inductive Edge (n r B : ℕ) where
  | anchor
  | inner (v : Literal n) (e : K2768.Edge r)
  | bind (v : Literal n) (i : Fin (r+1))
  | copy (v : Literal n) (c : Addr r)
  | cost (t : Slot B)
  | odd (v : Literal n) (c : Addr r) (t : Slot B)
  | request (v : Literal n) (c : Addr r) (t : Slot B)
  | fee (v : Literal n) (c : Addr r) (t : Slot B)
  deriving DecidableEq, Fintype

variable {n r B : ℕ}

def spec : Edge n r B → Node n r B × Node n r B × Fin 4
  | .anchor => (.root 0,.one,2)
  | .inner v e => (.cell v (K2768.ends e).1,.cell v (K2768.ends e).2,K2768.code e)
  | .bind v i => (.root i,.cell v (K2768.root i),3)
  | .copy v c => (.input v,.cell v (K2768.port (c,false)),3)
  | .cost t => (.one,.flag t,1)
  | .odd v c t => (.root 0,.bump v c t,1)
  | .request v c t => (.cell v (K2768.port (c,true)),.bump v c t,0)
  | .fee v c t => (.flag t,.bump v c t,0)

def group : Node n r B → Fin (r+1)
  | .root i => i
  | .cell _ x => K2768.group x
  | _ => 0

def Link (x y : Node n r B) : Prop := ∃ e, (spec e).2.2 ≠ 0 ∧
  (((spec e).1=x ∧ (spec e).2.1=y) ∨ ((spec e).1=y ∧ (spec e).2.1=x))

abbrev Reach (x y : Node n r B) := Relation.ReflTransGen Link x y

theorem back (e : Edge n r B) (nz : (spec e).2.2 ≠ 0) : Reach (spec e).2.1 (spec e).1 :=
  .single ⟨e,nz,Or.inr ⟨rfl,rfl⟩⟩

theorem rev {x y : Node n r B} (p : Reach x y) : Reach y x := by
  induction p with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨e,h,ends⟩ := he
    exact .head ⟨e,h,ends.symm⟩ ih

theorem inCell (v : Literal n) {x y : K2768.Node r} (p : K2768.Reach x y) :
    Reach (B:=B) (.cell v x) (.cell v y) := by
  induction p with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨e,h,⟨ea,eb⟩|⟨ea,eb⟩⟩ := he
    · exact ih.tail ⟨.inner v e,h,Or.inl ⟨congrArg _ ea,congrArg _ eb⟩⟩
    · exact ih.tail ⟨.inner v e,h,Or.inr ⟨congrArg _ ea,congrArg _ eb⟩⟩

theorem cellPath (v : Literal n) (x : K2768.Node r) :
    Reach (B:=B) (.cell v x) (.root (K2768.group x)) :=
  (inCell v (K2768.toRoot x)).trans (back (.bind v _) (by norm_num [spec]))

theorem toRoot (x : Node n r B) : Reach x (.root (group x)) := by
  cases x with
  | root => exact .refl
  | one => exact back .anchor (by norm_num [spec])
  | cell v x => exact cellPath v x
  | input v =>
    let c : Addr r := fun _ => false
    exact (rev (back (.copy v c) (by norm_num [spec]))).trans (cellPath v (K2768.port (c,false)))
  | flag t => exact (back (.cost t) (by norm_num [spec])).trans (back .anchor (by norm_num [spec]))
  | bump v c t => exact back (.odd v c t) (by norm_num [spec])

theorem root_group (i : Fin (r+1)) : K2768.group (K2768.root i) = i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [K2768.group,K2768.root]

theorem same (x y : Node n r B) : Reach x y ↔ group x=group y := by
  constructor
  · intro p
    induction p with
    | refl => rfl
    | tail _ he ih =>
      apply ih.trans
      obtain ⟨e,nz,p⟩ := he
      have eq : group (spec e).1 = group (spec e).2.1 := by
        cases e with
        | inner v e => exact (K2768.reach_iff_group _ _).1 (K2768.reach_symm (K2768.hardBack e nz))
        | bind v i => exact (root_group i).symm
        | copy v c => rfl
        | _ => simp_all [group,spec]
      rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact eq
      · exact eq.symm
  · intro eq
    exact (toRoot x).trans (eq ▸ rev (toRoot y))

theorem sizes (n r B : ℕ) :
    Fintype.card (Node n r B) ≤ 64*(n+1)*(r+B+2)*(2^r+1) ∧
    Fintype.card (Edge n r B) ≤ 64*(n+1)*(r+B+2)*(2^r+1) := by
  obtain ⟨a,b⟩ := K2768.sizes r
  have a' := Nat.mul_le_mul_left (2*n) a
  have b' := Nat.mul_le_mul_left (2*n) b
  rw [← Fintype.card_congr (Node.proxyTypeEquiv n r B), ← Fintype.card_congr (Edge.proxyTypeEquiv n r B)]
  simp [Literal,Addr,Slot]
  constructor <;> nlinarith only [a',b',Nat.zero_le n,Nat.zero_le B,Nat.zero_le r,Nat.zero_le (2^r),
    Nat.zero_le (n*B),Nat.zero_le (n*r),Nat.zero_le (n*2^r),Nat.zero_le (r*2^r),
    Nat.zero_le (B*2^r),Nat.zero_le (n*r*2^r),Nat.zero_le (n*B*2^r)]

end Bank

namespace Bank
variable {n r B : ℕ}

noncomputable abbrev ni := Fintype.equivFin (Node n r B)
noncomputable abbrev ei := Fintype.equivFin (Edge n r B)

noncomputable def network (n r B : ℕ) :
    Network n r (Fintype.card (Node n r B)) (Fintype.card (Edge n r B)) where
  source := ni (.root 0)
  port v := ni (.input v)
  tail e := ni (spec (ei.symm e)).1
  head e := ni (spec (ei.symm e)).2.1
  kind e := (spec (ei.symm e)).2.2
  group x := group (ni.symm x)
  inj := fun _ _ eq => Node.input.inj (ni.injective eq)
  offSource := fun _ eq => by cases ni.injective eq
  sourceGroup := by simp [group]
  portGroup := by intro i; simp [group]
  components := by
    intro x y
    let R := Links (N:=Fintype.card (Node n r B)) (q:=Fintype.card (Edge n r B)) (fun e => ni (spec (ei.symm e)).1) (fun e => ni (spec (ei.symm e)).2.1)
      (fun e => (spec (ei.symm e)).2.2)
    have convert (u v : Node n r B) : R (ni u) (ni v) ↔ Link u v := by
      constructor
      · rintro ⟨e,h,p⟩
        exact ⟨ei.symm e,h,by simpa using p⟩
      · rintro ⟨e,h,p⟩
        refine ⟨ei e,by simpa using h,by simpa using p⟩
    constructor
    · intro path
      apply (same _ _).1
      induction path with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail ((convert _ _).1 (by simpa using h))
    · intro eq
      have p := (same _ _).2 eq
      have lift {u v : Node n r B} (q : Reach u v) : Relation.ReflTransGen R (ni u) (ni v) := by
        induction q with
        | refl => exact .refl
        | tail _ h ih => exact ih.tail ((convert _ _).2 h)
      simpa using lift p

def D (h : Node n r B → ℤ) (e : Edge n r B) := h (spec e).2.1 - h (spec e).1

structure Fit (S : Finset (Literal n)) (h : Node n r B → ℤ) : Prop where
  zero : h (.root 0)=0
  input : ∀ v, h (.input v)=(if v∈S then 2 else 0)
  bounded : ∀ x, -(2:ℤ)≤h x ∧ h x≤2
  walls : ∀ e, WallOK (spec e).2.2 (D h e)

theorem draw (S : Finset (Literal n)) (t : Edge n r B → ℤ → ℕ) :
    (network n r B).Draw (fun e => t (ei.symm e)) S B ↔
      ∃ h, Fit S h ∧ (∑ e, t e (D h e)) ≤ B := by
  rw [Network.draw_iff]
  have fit (h : Fin (Fintype.card (Node n r B)) → ℤ) :
      (network n r B).Fit S h ↔ Fit S (h ∘ ni) := by
    constructor
    · intro f
      refine ⟨f.anchor,f.ports,fun _ => f.range _,fun e => ?_⟩
      simpa [network,Network.diff,D] using f.walls (ei e)
    · intro f
      refine ⟨f.zero,f.input,fun x => ?_,fun e => ?_⟩
      · simpa using f.bounded (ni.symm x)
      · exact f.walls (ei.symm e)
  have cost (h : Fin (Fintype.card (Node n r B)) → ℤ) :
      (network n r B).cost (fun e => t (ei.symm e)) h = ∑ e, t e (D (h ∘ ni) e) := by
    symm
    apply Fintype.sum_equiv ei
    intro e
    simp [Network.diff,network,D]
  constructor
  · rintro ⟨h,f,k⟩
    exact ⟨_,(fit h).1 f,by rwa [←cost]⟩
  · rintro ⟨h,f,k⟩
    let z := h ∘ ni.symm
    have eq : z ∘ ni = h := by funext x; simp [z]
    exact ⟨z,(fit z).2 (eq ▸ f),by rwa [cost,eq]⟩

end Bank

namespace Bank
variable {n r B : ℕ}
abbrev Table (n r B : ℕ) := Addr r → Slot B → Word n

def toll (a : Table n r B) : Edge n r B → ℤ → ℕ
  | .cost _,d => if d=1 then 1 else 0
  | .fee v c t,d => if a c t v.1 ≠ v.2 ∧ d=1 then B+1 else 0
  | _,_ => 0

def address (h : Node n r B → ℤ) : Addr r :=
  fun j => decide (h (.root j.succ) % 2 = 1)

theorem selected {h : Node n r B → ℤ} {S} (fit : Fit S h) (v : Literal n) :
    h (.cell v (K2768.port (address h,true))) = h (.input v) := by
  have bind (i : Fin (r+1)) : h (.cell v (K2768.root i)) = h (.root i) := by
    have k := fit.walls (.bind v i)
    change h (.cell v (K2768.root i))-h (.root i)=0 at k
    omega
  have z : h (.cell v .s)=0 := (bind 0).trans fit.zero
  have bits (j : Fin r) : h (.cell v (K2768.seed j)) % 2 = K2768.Bit (address h j) := by
    have eq := bind j.succ
    simp only [K2768.root,Fin.cases_succ] at eq
    rw [show K2768.seed j = K2768.Node.hub j false from rfl,eq]
    simp only [address,K2768.Bit, Bool.decide_iff]
    split <;> omega
  have active := K2768.core_forced (g:=address h) (fun x => h (.cell v x)) z bits
    (fun e => fit.walls (.inner v e))
  have copy := fit.walls (.copy v (address h))
  change h (.cell v (K2768.port (address h,false))) - h (.input v) = 0 at copy
  exact active.trans (by omega)

def bills : Slot B ↪ Edge n r B := ⟨Edge.cost, fun _ _ => Edge.cost.inj⟩

theorem read {a : Table n r B} {h} {S} (fit : Fit S h)
    (due : (∑ e, toll a e (D h e)) ≤ B) : ∃ c t, fits (a c t) S := by
  classical
  have unit : h .one=1 := by
    have k := fit.walls .anchor
    change h .one - h (.root 0)=1 at k
    rw [fit.zero] at k
    omega
  have low : ∃ t, h (.flag t) = 0 := by
    by_contra! no
    have pay (t : Slot B) : toll a (bills t) (D h (bills t))=1 := by
      have wall := fit.walls (.cost t)
      change (h (.flag t)-h .one).natAbs=1 at wall
      have neq := no t
      have d : h (.flag t)-h .one=1 := by omega
      change (if h (.flag t)-h .one=1 then (1:ℕ) else 0)=1
      rw [ite_eq_left d]
    let f (e : Edge n r B) := toll a e (D h e)
    have sub := Finset.sum_le_sum_of_subset (f:=f) (Finset.subset_univ (Finset.univ.map bills))
    simp only [Finset.sum_map, f, pay, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at sub
    omega
  obtain ⟨t,zero⟩ := low
  refine ⟨address h,t,?_⟩
  intro v hv
  by_contra bad
  have x := (selected fit v).trans (fit.input v)
  rw [ite_eq_left hv] at x
  have k := fit.walls (.request v (address h) t)
  change (h (.bump v (address h) t)-h (.cell v (K2768.port (address h,true)))).natAbs ≤ 1 at k
  have l := fit.walls (.fee v (address h) t)
  change (h (.bump v (address h) t)-h (.flag t)).natAbs ≤ 1 at l
  have one : D h (.fee v (address h) t)=1 := by
    change h (.bump v (address h) t)-h (.flag t)=1
    omega
  have fee := Finset.single_le_sum (f:=fun e => toll a e (D h e)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (.fee v (address h) t))
  have big : toll a (.fee v (address h) t) (D h (.fee v (address h) t)) = B+1 := by
    exact ite_eq_left ⟨bad,one⟩
  rw [big] at fee
  omega

end Bank

namespace Bank
variable {n r B : ℕ}
noncomputable def switches (g : Addr r) (S : Finset (Literal n)) (v : Literal n)
    (i : K2768.Terminal r) : Bool :=
  decide (v∈S ∧ (i.2=false ∨ i.1=g))

theorem paired (g : Addr r) (S : Finset (Literal n)) (v : Literal n) :
    switches g S v (g,false) = switches g S v (g,true) := by simp [switches]

noncomputable def value (g : Addr r) (s : Slot B) (S : Finset (Literal n)) : Node n r B → ℤ
  | .root i => Fin.cases 0 (fun j => K2768.Bit (g j)) i
  | .one => 1
  | .input v => if v∈S then 2 else 0
  | .cell v x => K2768.heights g (switches g S v) x
  | .flag t => if t=s then 0 else 2
  | .bump v c t => if t≠s ∨ (c=g ∧ v∈S) then 1 else -1

theorem output (g : Addr r) (s : Slot B) (S : Finset (Literal n)) (v : Literal n) (c : Addr r) :
    value g s S (.cell v (K2768.port (c,true))) = if c=g ∧ v∈S then 2 else 0 := by
  have hp := (K2768.core_build g (switches g S v) (paired g S v)).2.2.1 (c,true)
  simpa [value,switches,K2768.VBit,and_comm] using hp

theorem inputCopy (g : Addr r) (s : Slot B) (S : Finset (Literal n)) (v : Literal n) (c : Addr r) :
    value g s S (.cell v (K2768.port (c,false))) = if v∈S then 2 else 0 := by
  have hp := (K2768.core_build g (switches g S v) (paired g S v)).2.2.1 (c,false)
  simpa [value,switches,K2768.VBit] using hp

theorem built (g : Addr r) (s : Slot B) (S : Finset (Literal n)) : Fit S (value g s S) := by
  refine ⟨rfl,fun _ => rfl,?_,?_⟩
  · intro x
    cases x with
    | root i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [value]
      · cases eq : g j <;> simp [value,K2768.Bit,eq]
    | one => norm_num [value]
    | input v => by_cases yes : v∈S <;> simp [value,yes]
    | cell v x =>
      rcases (K2768.core_build g (switches g S v) (paired g S v)).2.1 x with eq|eq|eq <;>
        simp [value,eq]
    | flag t => by_cases eq : t=s <;> simp [value,eq]
    | bump v c t => simp only [value]; split <;> norm_num
  · intro e
    cases e with
    | anchor => norm_num [spec,D,WallOK,value]
    | inner v e => exact (K2768.core_build g (switches g S v) (paired g S v)).2.2.2.2 e
    | bind v i =>
      change value g s S (.cell v (K2768.root i)) - value g s S (.root i) = 0
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [value,K2768.root,K2768.heights]
    | copy v c =>
      change value g s S (.cell v (K2768.port (c,false))) - value g s S (.input v) = 0
      rw [inputCopy]; simp [value]
    | cost t => by_cases eq : t=s <;> norm_num [spec,D,value,WallOK,eq]
    | odd v c t =>
      change (value g s S (.bump v c t) - value g s S (.root 0)).natAbs=1
      simp only [value, Fin.cases_zero,sub_zero]
      split <;> decide
    | request v c t =>
      change (value g s S (.bump v c t) - value g s S (.cell v (K2768.port (c,true)))).natAbs≤1
      rw [output]
      by_cases high : c=g ∧ v∈S <;> by_cases cheap : t=s <;> norm_num [value,high,cheap]
    | fee v c t =>
      change (value g s S (.bump v c t) - value g s S (.flag t)).natAbs ≤ 1
      by_cases high : c=g ∧ v∈S <;> by_cases cheap : t=s <;> norm_num [value,high,cheap]

theorem paid (a : Table n r B) (g : Addr r) (s : Slot B) (S : Finset (Literal n))
    (agrees : fits (a g s) S) : (∑ e, toll a e (D (value g s S) e)) ≤ B := by
  classical
  let f (e : Edge n r B) := toll a e (D (value g s S) e)
  have onlyBills (e : Edge n r B) (outside : e ∉ Finset.univ.map bills) : f e=0 := by
    cases e with
    | cost t => exact False.elim (outside (Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩))
    | fee v c t =>
      by_cases yes : c=g ∧ v∈S
      · obtain ⟨rfl,hv⟩ := yes
        by_cases same : t=s
        · subst t
          simp [f,toll,agrees _ hv]
        · simp [f,toll,D,spec,value,same]
      · by_cases same : t=s <;> simp [f,toll,D,spec,value,same,yes]
    | _ => rfl
  have eq := Finset.sum_subset (f:=f) (Finset.subset_univ (Finset.univ.map bills)) (fun e _ => onlyBills e)
  have each (t : Slot B) : f (bills t) = if t≠s then 1 else 0 := by
    change (if (if t=s then (0:ℤ) else 2) - 1 = 1 then (1:ℕ) else 0) = _
    by_cases same : t=s <;> norm_num [same]
  change (∑ e, f e) ≤ B
  rw [← eq,Finset.sum_map]
  calc
    (∑ t, f (bills t)) = ∑ t : Slot B, (if t≠s then 1 else 0) := Finset.sum_congr rfl (fun t _ => each t)
    _ = (Finset.univ.erase s).card := by
      have eqf : Finset.univ.filter (fun t : Slot B => t≠s) = Finset.univ.erase s := by
        ext t
        simp
      rw [←eqf]
      exact Finset.sum_boole _ _
    _ ≤ B := by simp [Slot]

theorem table_iff (a : Table n r B) (S : Finset (Literal n)) :
    (network n r B).Draw (fun e => toll a (ei.symm e)) S B ↔ ∃ g s, fits (a g s) S := by
  rw [draw]
  constructor
  · rintro ⟨h,hf,fee⟩
    exact read hf fee
  · rintro ⟨g,s,yes⟩
    exact ⟨_,built g s S,paid a g s S yes⟩

end Bank

namespace Bank
variable {n r B : ℕ}

theorem program (A : Finset (Word n)) (bound : A.card ≤ 2^r*(B+1)) :
    ∃ t, ∀ S, (network n r B).Draw t S B ↔ ∃ w ∈ A, fits w S := by
  classical
  rcases A.eq_empty_or_nonempty with empty|⟨w,hw⟩
  · subst A
    let t (_ : Edge n r B) (_ : ℤ) := B+1
    refine ⟨fun e => t (ei.symm e),fun S => ?_⟩
    rw [draw]
    constructor
    · rintro ⟨h,_,fee⟩
      have pos := Finset.single_le_sum (f:=fun e => t e (D h e)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (.anchor : Edge n r B))
      exact False.elim ((Nat.not_succ_le_self B) (pos.trans fee))
    · simp
  let Slots := Addr r × Slot B
  have card : Fintype.card ↥A ≤ Fintype.card Slots := by
    simpa [Slots,Addr,Slot,Fintype.card_fun] using bound
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le card
  let _ : Nonempty ↥A := ⟨⟨w,hw⟩⟩
  let d : Slots → ↥A := Function.invFun emb
  have inv (x : ↥A) : d (emb x) = x := Function.leftInverse_invFun emb.injective x
  let a : Table n r B := fun c j => (d (c,j)).val
  refine ⟨fun e => toll a (ei.symm e),fun S => ?_⟩
  rw [table_iff]
  constructor
  · rintro ⟨c,j,ok⟩
    exact ⟨_,(d (c,j)).property,ok⟩
  · rintro ⟨v,hv,ok⟩
    let x : ↥A := ⟨v,hv⟩
    refine ⟨(emb x).1,(emb x).2,?_⟩
    change fits (d (emb x)).val S
    rw [inv]
    exact ok

end Bank

end PEqualNP.Outside.L_lib_2915_aux

open PEqualNP.Outside.L_lib_2915_aux

theorem PEqualNP.Outside.L_lib_2915 : (∀ n r B : Nat, let V := Fin n × Bool
  let W := Fin n → Bool
  let target := fun (A : Finset W) (S : Finset V) =>
    ∃ w ∈ A, ∀ v ∈ S, w v.1 = v.2
  let models := fun (N q : Nat) (s : Fin N) (port : V → Fin N)
      (a b : Fin q → Fin N) (kind : Fin q → Fin 4)
      (toll : Fin q → Int → Nat) (S : Finset V) =>
    ∃ (h : Fin N → Int) (f : Fin N → Nat → Fin 3) (mid : Fin q → Fin 3),
      h s = 0 ∧ (∀ v, h (port v) = (if v ∈ S then 2 else 0)) ∧
      (∀ i, f i 0 = 0 ∧ f i 12 = 0 ∧ (∀ t < 12, f i t ≠ f i (t+1)) ∧
        (∑ t ∈ Finset.range 12, if ((f i t).val+1) % 3 = (f i (t+1)).val
          then (1 : Int) else -1) = 6*h i) ∧
      (∀ e, mid e ≠ f (a e) 12 ∧ mid e ≠ f (b e) 12 ∧
        let d := h (b e)-h (a e)
        if kind e = 0 then d.natAbs ≤ 1 else if kind e = 1 then d.natAbs = 1
        else if kind e = 2 then d = 1 else d = 0) ∧
      (∑ e : Fin q, toll e (h (b e)-h (a e))) ≤ B
  let host := fun (N q : Nat) (s : Fin N) (port : V → Fin N)
      (a b : Fin q → Fin N) (kind : Fin q → Fin 4) =>
    Function.Injective port ∧ (∀ i, port i ≠ s) ∧
    ∃ group : Fin N → Fin (r+1), group s = 0 ∧ (∀ i, group (port i) = 0) ∧
      let link := fun u v : Fin N => ∃ e, kind e ≠ 0 ∧
        ((a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u))
      ∀ u v, Relation.ReflTransGen link u v ↔ group u = group v
  let limit := 64*(n+1)*(r+B+2)*(2^r+1)
  (∃ N q : Nat, N ≤ limit ∧ q ≤ limit ∧ ∃ s port a b kind,
    host N q s port a b kind ∧ ∀ A : Finset W, A.card ≤ 2^r*(B+1) →
      ∃ toll, ∀ S, models N q s port a b kind toll S ↔ target A S) ∧
  ∀ N q s port a b kind, host N q s port a b kind → ∀ toll (A : Finset W),
    (∀ S, models N q s port a b kind toll S ↔ target A S) → A.card ≤ 2^r*(B+1)) := by
  intro n r B
  dsimp only
  constructor
  · let G := Bank.network n r B
    obtain ⟨hn,hq⟩ := Bank.sizes n r B
    refine ⟨_,_,hn,hq,G.source,G.port,G.tail,G.head,G.kind,?_,?_⟩
    · exact ⟨G.inj,G.offSource,G.group,G.sourceGroup,G.portGroup,G.components⟩
    · exact fun A small => Bank.program A small
  · rintro N q s port a b kind ⟨inj,off,group,zero,ports,components⟩ toll A recognize
    let G : Network n r N q := ⟨s,port,a,b,kind,group,inj,off,zero,ports,components⟩
    exact G.capacity toll A recognize
