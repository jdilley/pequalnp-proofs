import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2952_aux
open Finset

abbrev Word (I : Type) := I → Fin 3
def Line {I} (a b c : Word I) := ∀ i, a i + b i + c i = 0
def Good {I} (S : Finset (Word I)) := ∀ i, (∀ u ∈ S, ∀ v ∈ S, u i = v i) ∨
    (∀ u ∈ S, ∀ v ∈ S, u i = v i → u = v)

lemma line_rot {I} {a b c : Word I} (h : Line a b c) : Line b c a := by
  intro i
  simpa [add_comm, add_left_comm, add_assoc] using h i

lemma line_swap {I} {a b c : Word I} (h : Line a b c) : Line b a c := by
  intro i
  simpa [add_comm, add_left_comm, add_assoc] using h i

lemma three_rule (a b c : Fin 3) : a+b+c = 0 ↔
    (a=b ∧ b=c) ∨ (a≠b ∧ a≠c ∧ b≠c) := by decide +revert

lemma good_triple {I} [DecidableEq (Word I)] {a b c : Word I} (h : Line a b c) : Good {a,b,c} := by
  classical
  intro i
  rcases (three_rule ..).mp (h i) with h|h
  · left
    simp only [mem_insert, mem_singleton]
    rintro u (rfl|rfl|rfl) v (rfl|rfl|rfl) <;> grind
  · right
    simp only [mem_insert, mem_singleton]
    rintro u (rfl|rfl|rfl) v (rfl|rfl|rfl) <;> grind

lemma line_of_good {I} {S : Finset (Word I)} (h : Good S) {a b c}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    Line a b c := by
  intro i
  apply (three_rule ..).mpr
  rcases h i with p|p
  · exact Or.inl ⟨p _ ha _ hb,p _ hb _ hc⟩
  · exact Or.inr ⟨fun e => hab (p _ ha _ hb e), fun e => hac (p _ ha _ hc e),
      fun e => hbc (p _ hb _ hc e)⟩

lemma good_small {I} {S : Finset (Word I)} (h : S.card ≤ 2) : Good S := by
  classical
  intro i
  by_cases hc : ∀ u ∈ S, ∀ v ∈ S, u i = v i
  · exact Or.inl hc
  right
  intro u hu v hv huv
  by_contra hne
  have sub : {u,v} ⊆ S := by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl|rfl <;> assumption
  have eq := Finset.eq_of_subset_of_card_le sub (by simpa [hne] using h)
  apply hc
  rw [← eq]
  simp only [mem_insert, mem_singleton]
  rintro a (rfl|rfl) b (rfl|rfl) <;> grind

lemma good_bound {I} {S : Finset (Word I)} (h : Good S) : S.card ≤ 3 := by
  classical
  by_contra! hh
  obtain ⟨u,hu,v,hv,hn⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ v i := by by_contra! e; exact hn (funext e)
  rcases h i with p|p
  · exact hi (p _ hu _ hv)
  · have inj : Set.InjOn (fun w : Word I => w i) S := p
    have n := Finset.card_le_univ (S.image (fun w => w i))
    rw [Finset.card_image_of_injOn inj] at n
    simp at n
    omega

def bit (b : Bool) : Fin 3 := if b then 1 else 0
lemma bit_inj : Function.Injective bit := by decide
lemma capbit (a b c : Bool) (h : bit a + bit b + bit c = 0) : a=b := by
  decide +revert
lemma capneg (a b c : Bool) (h : -bit a + -bit b + -bit c = 0) : a=b := by
  decide +revert

noncomputable def embedOfCard (A B : Type) [Fintype A] [Fintype B]
    (h : Fintype.card A ≤ Fintype.card B) : A ↪ B :=
  Classical.choice (Function.Embedding.nonempty_of_card_le h)

abbrev Edge (n : Nat) := Fin 3 × Fin n × Fin n
abbrev Tri (n : Nat) := Fin n × Fin n × Fin n
abbrev X (n c : Nat) := (Bool × Edge n) ⊕ Fin c
def posE {n c} (e : Edge n) : X n c := .inl (true,e)
def junk {n c} : Edge n ⊕ Fin c → X n c
  | .inl e => .inl (false,e)
  | .inr j => .inr j

def xyz {n} (u : Tri n) : Fin 3 → Edge n := ![(0,u.1,u.2.1),(1,u.2.1,u.2.2),(2,u.2.2,u.1)]

def edgeBits {n k} (name : Fin n → Fin k → Bool) (e : Edge n) (p : Fin 3 × Fin k) : Fin 3 :=
  if p.1 = e.1 then bit (name e.2.1 p.2)
  else if p.1 = e.1+1 then -bit (name e.2.2 p.2) else 0

lemma cyc_ne (i : Fin 3) : i+1 ≠ i := by decide +revert

lemma edges_cap {n k} {name : Fin n → Fin k → Bool} (hn : Function.Injective name)
    (i : Fin 3) (a b c d e f : Fin n)
    (h : Line (edgeBits name (i,a,b)) (edgeBits name (i,c,d)) (edgeBits name (i,e,f))) :
    (a,b) = (c,d) := by
  apply Prod.ext <;> apply hn <;> funext j
  · exact capbit _ _ _ (by simpa [edgeBits] using h (i,j))
  · exact capneg _ _ _ (by simpa [edgeBits,cyc_ne] using h (i+1,j))

lemma edges_match {n k} {name : Fin n → Fin k → Bool} (hn : Function.Injective name)
    (a b c d e f : Fin n)
    (h : Line (edgeBits name (0,a,b)) (edgeBits name (1,c,d)) (edgeBits name (2,e,f))) :
    a=f ∧ b=c ∧ d=e := by
  have h0 := fun j => h ((0 : Fin 3),j)
  have h1 := fun j => h ((1 : Fin 3),j)
  have h2 := fun j => h ((2 : Fin 3),j)
  have m (x y : Bool) : bit x + -bit y = 0 ↔ x=y := by decide +revert
  have m' (x y : Bool) : -bit x + bit y = 0 ↔ x=y := by decide +revert
  refine ⟨hn (funext fun j => (m _ _).mp ?_),hn (funext fun j => (m' _ _).mp ?_),
    hn (funext fun j => (m' _ _).mp ?_)⟩
  · simpa [edgeBits] using h0 j
  · simpa [edgeBits] using h1 j
  · simpa [edgeBits] using h2 j

lemma edges_line {n k} (name : Fin n → Fin k → Bool) (u : Tri n) :
    Line (edgeBits name (xyz u 0)) (edgeBits name (xyz u 1)) (edgeBits name (xyz u 2)) := by
  rintro ⟨i,j⟩
  fin_cases i <;> simp [xyz,edgeBits]

noncomputable section
open Classical

variable {n k m c : Nat} {I : Type}
structure Canvas (n k m c : Nat) (I : Type) where
  coord : I ≃ Fin 2 ⊕ Fin m
  frame : (Fin 3 × Fin k) ↪ Fin m
  name : Fin n ↪ (Fin k → Bool)
  code : (Edge n ⊕ Fin c) ↪ (Fin m → Bool)

namespace Canvas
variable (g : Canvas n k m c I)

def paint (mark tag : Fin 3) (v : Word (Fin m)) (i : I) : Fin 3 :=
  Sum.elim (fun h : Fin 2 => if h=0 then mark else tag) v (g.coord i)

lemma mark_at (a b : Fin 3) (v) : g.paint a b v (g.coord.symm (.inl 0)) = a := by simp [paint]
lemma tag_at (a b : Fin 3) (v) : g.paint a b v (g.coord.symm (.inl 1)) = b := by simp [paint]
lemma data_at (a b : Fin 3) (v j) : g.paint a b v (g.coord.symm (.inr j)) = v j := by simp [paint]

def extend (v : Word (Fin 3 × Fin k)) : Word (Fin m) :=
  Function.extend g.frame v (fun _ => 0)

lemma extend_at (v j) : g.extend v (g.frame j) = v j :=
  g.frame.injective.extend_apply _ _ _

def edge (e : Edge n) := g.paint 0 e.1 (g.extend (edgeBits g.name e))
def bad (j : Edge n ⊕ Fin c) := g.paint 1 0 (fun i => bit (g.code j i))

def label : X n c → Word I
  | .inl (true,e) => g.edge e
  | .inl (false,e) => g.bad (.inl e)
  | .inr j => g.bad (.inr j)

lemma sources (x : X n c) : (∃ e, x = posE e) ∨ (∃ j, x = junk j) := by
  rcases x with ⟨(_|_),e⟩|j
  · exact Or.inr ⟨.inl e,rfl⟩
  · exact Or.inl ⟨e,rfl⟩
  · exact Or.inr ⟨.inr j,rfl⟩

lemma label_pos (e : Edge n) : g.label (posE e) = g.edge e := rfl
lemma label_junk (j : Edge n ⊕ Fin c) : g.label (junk j) = g.bad j := by cases j <;> rfl

lemma label_inj : Function.Injective g.label := by
  intro x y eq
  rcases sources x with ⟨⟨i,a,b⟩,rfl⟩|⟨s,rfl⟩ <;> rcases sources y with ⟨⟨j,d,e⟩,rfl⟩|⟨t,rfl⟩
  all_goals simp only [label_pos,label_junk,edge,bad] at eq
  case inl.inl =>
    have ij := congrFun eq (g.coord.symm (.inl 1))
    simp only [tag_at] at ij
    change i = j at ij
    subst j
    have obs := fun p => congrFun eq (g.coord.symm (.inr (g.frame p)))
    simp only [data_at,extend_at] at obs
    have ad : a=d := g.name.injective (funext fun h => bit_inj (by simpa [edgeBits] using obs (i,h)))
    have be : b=e := g.name.injective (funext fun h => bit_inj (by simpa [edgeBits,cyc_ne] using obs (i+1,h)))
    subst d; subst e; rfl
  case inr.inr =>
    have st : s=t := g.code.injective (funext fun i => bit_inj (by simpa only [data_at] using congrFun eq (g.coord.symm (.inr i))))
    rw [st]
  all_goals have h := congrFun eq (g.coord.symm (.inl 0)); simp only [mark_at] at h; contradiction

lemma triangle (u : Tri n) : Line (g.edge (xyz u 0)) (g.edge (xyz u 1)) (g.edge (xyz u 2)) := by
  intro i
  obtain ⟨j,rfl⟩ := g.coord.symm.surjective i
  cases j with
  | inl j => fin_cases j <;> simp [edge,mark_at,tag_at,xyz]
  | inr j =>
    simp only [edge,data_at]
    by_cases h : ∃ p, g.frame p = j
    · obtain ⟨p,rfl⟩ := h
      simpa only [extend_at] using edges_line g.name u p
    · simp [extend, Function.extend, h]

end Canvas
end

namespace Canvas
variable {n k m c : Nat} {I : Type} (g : Canvas n k m c I)

lemma three_edges {S : Finset (Word I)} {x y z : Edge n}
    (hx : g.edge x ∈ S) (hy : g.edge y ∈ S) (hz : g.edge z ∈ S)
    (hn : x ≠ y) (h : Line (g.edge x) (g.edge y) (g.edge z)) :
    ∃ u : Tri n, ∀ i, g.edge (xyz u i) ∈ S := by
  rcases x with ⟨i,a,b⟩
  rcases y with ⟨j,d,e⟩
  rcases z with ⟨l,f,v⟩
  have tags := h (g.coord.symm (.inl 1))
  simp only [edge,tag_at] at tags
  have obs := fun p => h (g.coord.symm (.inr (g.frame p)))
  simp only [edge,data_at,extend_at] at obs
  rcases (three_rule i j l).mp tags with ⟨rfl,rfl⟩|⟨hij,hil,hjl⟩
  · exact (hn (congrArg (Prod.mk i) (edges_cap g.name.injective i a b d e f v obs))).elim
  have ordered (a b d e f v : Fin n) (ha : g.edge (0,a,b) ∈ S) (hd : g.edge (1,d,e) ∈ S)
      (hf : g.edge (2,f,v) ∈ S) (hh : Line (edgeBits g.name (0,a,b)) (edgeBits g.name (1,d,e))
        (edgeBits g.name (2,f,v))) : ∃ u : Tri n, ∀ i, g.edge (xyz u i) ∈ S := by
    obtain ⟨rfl,rfl,rfl⟩ := edges_match g.name.injective _ _ _ _ _ _ hh
    exact ⟨(a,b,e), fun i => by fin_cases i <;> assumption⟩
  have obs' : Line (edgeBits g.name (i,a,b)) (edgeBits g.name (j,d,e)) (edgeBits g.name (l,f,v)) := obs
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact ordered _ _ _ _ _ _ hx hy hz obs'
    | exact ordered _ _ _ _ _ _ hy hz hx (line_rot obs')
    | exact ordered _ _ _ _ _ _ hz hx hy (line_rot (line_rot obs'))
    | exact ordered _ _ _ _ _ _ hy hx hz (line_swap obs')
    | exact ordered _ _ _ _ _ _ hx hz hy (line_rot (line_swap obs'))
    | exact ordered _ _ _ _ _ _ hz hy hx (line_rot (line_rot (line_swap obs')))

lemma classify {S : Finset (Word I)} (hs : Good S) (hc : S.card = 3)
    (hr : ∀ w ∈ S, ∃ x, g.label x = w) : ∃ u : Tri n, ∀ i, g.edge (xyz u i) ∈ S := by
  classical
  obtain ⟨a,b,d,hab,had,hbd,eq⟩ := Finset.card_eq_three.mp hc
  have ha : a ∈ S := by simp [eq]
  have hb : b ∈ S := by simp [eq]
  have hd : d ∈ S := by simp [eq]
  obtain ⟨x,rfl⟩ := hr _ ha
  obtain ⟨y,rfl⟩ := hr _ hb
  obtain ⟨z,rfl⟩ := hr _ hd
  have h := line_of_good hs ha hb hd hab had hbd
  have mark := h (g.coord.symm (.inl 0))
  rcases sources x with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rcases sources y with ⟨y,rfl⟩|⟨y,rfl⟩ <;>
      rcases sources z with ⟨z,rfl⟩|⟨z,rfl⟩
  all_goals simp only [label_pos,label_junk,edge,bad,mark_at] at mark
  all_goals try exact False.elim (by revert mark; decide)
  · exact g.three_edges ha hb hd (fun e => hab (by rw [e])) h
  · have obs := fun i => h (g.coord.symm (.inr i))
    simp only [label_junk,bad,data_at] at obs
    have eqxy := g.code.injective (funext fun i => capbit _ _ _ (obs i))
    exact (hab (by rw [eqxy])).elim

end Canvas

def Cover {I} (A : Finset (Word I)) (b : Nat) :=
  ∃ bank : Fin b → Finset (Word I), (∀ w, w ∈ A ↔ ∃ j, w ∈ bank j) ∧ ∀ j, Good (bank j)

def Placed {U V : Type} (P : Finset U) (block : U → Finset V) (A : Finset V) :=
  (∀ u ∈ P, block u ⊆ A) ∧ (P : Set U).PairwiseDisjoint block

lemma placed_bound {U V : Type} {P : Finset U} {block : U → Finset V} {A : Finset V}
    (p : Placed P block A) (size : ∀ u, (block u).card = 3) : 3*P.card ≤ A.card := by
  classical
  have h : P.biUnion block ⊆ A := Finset.biUnion_subset.mpr p.1
  have hh := Finset.card_le_card h
  rw [Finset.card_biUnion p.2] at hh
  simpa [size,Nat.mul_comm] using hh

lemma good_sub {I} {S R : Finset (Word I)} (h : Good S) (sub : R ⊆ S) : Good R := by
  intro i
  rcases h i with p|p
  · exact Or.inl (fun a ha b hb => p a (sub ha) b (sub hb))
  · exact Or.inr (fun a ha b hb => p a (sub ha) b (sub hb))

lemma cover_add {I} [DecidableEq (Word I)] {A S : Finset (Word I)} {b}
    (sub : S ⊆ A) (hs : Good S) (h : Cover (A \ S) b) : Cover A (b+1) := by
  obtain ⟨banks,hb,hg⟩ := h
  refine ⟨Fin.cases S banks, ?_, ?_⟩
  swap
  · intro j; refine Fin.cases ?_ (fun j => ?_) j
    · exact hs
    · exact hg j
  intro w
  simp only [Fin.exists_fin_succ, Fin.cases_zero, Fin.cases_succ, ← hb, mem_sdiff]
  exact ⟨fun hw => by by_cases e : w ∈ S; exact Or.inl e; exact Or.inr ⟨hw,e⟩,
    fun hh => hh.elim (fun hw => sub hw) And.left⟩

lemma cover_of_pack {I U : Type} (block : U → Finset (Word I)) (size : ∀ u, (block u).card=3)
    (ok : ∀ u, Good (block u)) (b : Nat) (A : Finset (Word I)) (P : Finset U)
    (p : Placed P block A) (count : A.card ≤ 2*b+P.card) : Cover A b := by
  classical
  induction b generalizing A P with
  | zero =>
    have := placed_bound p size
    have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨Fin.elim0, ?_, fun j => j.elim0⟩
    simp [hA]
  | succ b ih =>
    by_cases ne : P.Nonempty
    · obtain ⟨u,hu⟩ := ne
      have sub := p.1 u hu
      apply cover_add sub (ok u)
      apply ih _ (P.erase u)
      · constructor
        · intro v hv w hw
          obtain ⟨hne,hv⟩ := mem_erase.mp hv
          exact mem_sdiff.mpr ⟨p.1 v hv hw, fun h => (Finset.disjoint_left.mp (p.2 hv hu hne)) hw h⟩
        · intro v hv z hz hn
          exact p.2 (mem_of_mem_erase hv) (mem_of_mem_erase hz) hn
      · rw [card_sdiff_of_subset sub, size, card_erase_of_mem hu]
        have := Finset.card_pos.mpr ⟨u,hu⟩
        omega
    · have hp := Finset.not_nonempty_iff_eq_empty.mp ne
      subst P
      obtain ⟨S,sub,hs⟩ := Finset.exists_subset_card_eq (min_le_right 2 A.card)
      apply cover_add sub (good_small (hs.trans_le (min_le_left ..)))
      apply ih _ ∅
      · simp [Placed]
      · rw [card_sdiff_of_subset sub, hs]
        simp only [card_empty] at *
        omega

lemma pack_of_cover {I U : Type} (block : U → Finset (Word I)) (size : ∀ u, (block u).card=3)
    (b : Nat) (A : Finset (Word I)) (h : Cover A b)
    (decode : ∀ S ⊆ A, Good S → S.card=3 → ∃ u, block u ⊆ S) :
    ∃ P : Finset U, Placed P block A ∧ A.card ≤ 2*b+P.card := by
  classical
  induction b generalizing A with
  | zero =>
    obtain ⟨bank,hb,_⟩ := h
    have ha : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun w hw => by simpa using (hb w).mp hw)
    exact ⟨∅,by simp [Placed],by simp [ha]⟩
  | succ b ih =>
    obtain ⟨bank,hb,hg⟩ := h
    let S := bank 0
    have sub : S ⊆ A := fun w hw => (hb w).mpr ⟨0,hw⟩
    have tail : Cover (A \ S) b := by
      refine ⟨fun j => bank j.succ \ S, ?_, fun j => good_sub (hg j.succ) sdiff_subset⟩
      intro w
      simp only [mem_sdiff,hb,Fin.exists_fin_succ]
      constructor
      · rintro ⟨hw,hn⟩
        rcases hw with hw|⟨j,hj⟩
        · exact (hn hw).elim
        · exact ⟨j,hj,hn⟩
      · rintro ⟨j,hj,hn⟩
        exact ⟨Or.inr ⟨j,hj⟩,hn⟩
    obtain ⟨P,p,count⟩ := ih _ tail (fun R hR => decode R (hR.trans sdiff_subset))
    have eqn := Finset.card_sdiff_add_card_eq_card sub
    have liftP : Placed P block A := ⟨fun u hu => (p.1 u hu).trans sdiff_subset,p.2⟩
    have hS := good_bound (hg 0)
    change S.card ≤ 3 at hS
    by_cases hh : S.card ≤ 2
    · exact ⟨P,liftP,by omega⟩
    obtain ⟨u,hu⟩ := decode S sub (hg 0) (by omega)
    have sep (v) (hv : v ∈ P) : Disjoint (block u) (block v) :=
      Finset.disjoint_left.mpr (fun w hw hvw => (mem_sdiff.mp (p.1 v hv hvw)).2 (hu hw))
    have nu : u ∉ P := by
      intro pu
      have ee := disjoint_self.mp (sep u pu)
      have := size u
      simp [ee] at this
    refine ⟨insert u P, ⟨?_,?_⟩,?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact hu.trans sub
      · exact liftP.1 v hv
    · intro v hv z hz hn
      rcases mem_insert.mp hv with rfl|hvP <;> rcases mem_insert.mp hz with rfl|hzP
      · exact (hn rfl).elim
      · exact sep _ hzP
      · exact (sep _ hvP).symm
      · exact p.2 hvP hzP hn
    · rw [card_insert_of_notMem nu]
      omega

noncomputable section
open Classical
namespace Canvas
variable {n k m c : Nat} {I : Type} (g : Canvas n k m c I)

def active (G : Finset (Edge n)) (q : Nat) : Finset (Word I) :=
  (univ.image (fun e : Edge n => g.label (.inl (decide (e ∈ G),e)))) ∪
    ((univ.filter (fun j : Fin c => j.val < q)).image (fun j => g.label (.inr j)))

lemma active_range {G q} {w : Word I} (hw : w ∈ g.active G q) : ∃ x, g.label x = w := by
  rcases mem_union.mp hw with h|h <;> obtain ⟨x,_,rfl⟩ := mem_image.mp h <;> exact ⟨_,rfl⟩

lemma edge_mem {G q} {e : Edge n} : g.edge e ∈ g.active G q ↔ e ∈ G := by
  change g.label (posE e) ∈ _ ↔ _
  constructor
  · intro h
    rcases mem_union.mp h with h|h <;> obtain ⟨x,_,hx⟩ := mem_image.mp h <;> have he := g.label_inj hx
    · simp only [posE,Sum.inl.injEq,Prod.mk.injEq,decide_eq_true_eq] at he
      exact he.2 ▸ he.1
    · cases he
  · intro h
    apply mem_union_left
    exact mem_image.mpr ⟨e,mem_univ _,by simp [h,posE]⟩

lemma active_card (G : Finset (Edge n)) (q : Nat) (hq : q ≤ c) :
    (g.active G q).card = 3*n*n + q := by
  let f := fun e : Edge n => g.label (.inl (decide (e ∈ G),e))
  let d := fun j : Fin c => g.label (.inr j)
  let J := univ.filter (fun j : Fin c => j.val < q)
  have hf : Function.Injective f := by
    intro e v eq
    exact congrArg Prod.snd (Sum.inl.inj (g.label_inj eq))
  have hd : Function.Injective d := fun _ _ eq => Sum.inr.inj (g.label_inj eq)
  have sep : Disjoint (univ.image f) (J.image d) := by
    apply Finset.disjoint_left.mpr
    intro w hw hv
    obtain ⟨e,_,rfl⟩ := mem_image.mp hw
    obtain ⟨j,_,eq⟩ := mem_image.mp hv
    cases g.label_inj eq
  have hJ : J.card = q := by
    let emb : Fin q ↪ Fin c := ⟨Fin.castLE hq, fun _ _ eq => Fin.ext (congrArg (fun j : Fin c => j.val) eq)⟩
    have hh : J = univ.map emb := by
      ext j
      simp only [J,mem_filter,mem_univ,true_and,mem_map]
      exact ⟨fun h => ⟨⟨j.val,h⟩,rfl⟩,fun ⟨v,eq⟩ => eq ▸ v.isLt⟩
    simp [hh]
  change ((univ.image f) ∪ J.image d).card = _
  rw [Finset.card_union_of_disjoint sep, card_image_of_injective _ hf, card_image_of_injective _ hd, hJ]
  simp [Edge,Nat.mul_assoc]

def block (u : Tri n) : Finset (Word I) := univ.image (fun i => g.edge (xyz u i))

lemma block_mem {u w} : w ∈ g.block u ↔ ∃ i, g.edge (xyz u i)=w := by simp [block]
lemma block_three (u : Tri n) : g.block u = {g.edge (xyz u 0),g.edge (xyz u 1),g.edge (xyz u 2)} := by
  ext w
  simp only [block_mem,Fin.exists_fin_succ,Fin.exists_fin_zero,or_false,mem_insert,mem_singleton]
  simp [eq_comm]

lemma tag_xyz (u : Tri n) (i : Fin 3) : (xyz u i).1 = i := by fin_cases i <;> rfl
lemma edge_inj : Function.Injective g.edge := by
  intro e v h
  exact congrArg Prod.snd (Sum.inl.inj (g.label_inj (a₁ := posE e) (a₂ := posE v) h))

lemma block_size (u : Tri n) : (g.block u).card = 3 := by
  have h : Function.Injective (fun i => g.edge (xyz u i)) := by
    intro i j eq
    simpa only [tag_xyz] using congrArg Prod.fst (g.edge_inj eq)
  simp [block,card_image_of_injective _ h]

lemma block_good (u : Tri n) : Good (g.block u) := by
  rw [g.block_three]
  exact good_triple (g.triangle u)

lemma placed_iff {P : Finset (Tri n)} {G q} : Placed P g.block (g.active G q) ↔
    (∀ u ∈ P, ∀ i, xyz u i ∈ G) ∧ (∀ i, Set.InjOn (fun u : Tri n => xyz u i) (↑P)) := by
  constructor
  · intro h
    constructor
    · intro u hu i
      exact g.edge_mem.mp (h.1 u hu (g.block_mem.mpr ⟨i,rfl⟩))
    · intro i u hu v hv eq
      by_contra hn
      apply Finset.disjoint_left.mp (h.2 hu hv hn) (g.block_mem.mpr ⟨i,rfl⟩)
      exact g.block_mem.mpr ⟨i,congrArg g.edge eq.symm⟩
  · rintro ⟨present,inj⟩
    constructor
    · intro u hu w hw
      obtain ⟨i,rfl⟩ := g.block_mem.mp hw
      exact g.edge_mem.mpr (present u hu i)
    · intro u hu v hv hn
      apply Finset.disjoint_left.mpr
      intro w hw hw'
      obtain ⟨i,rfl⟩ := g.block_mem.mp hw
      obtain ⟨j,eq⟩ := g.block_mem.mp hw'
      have matchE := g.edge_inj eq
      have ji : j=i := by simpa only [tag_xyz] using congrArg Prod.fst matchE
      subst j
      exact hn (inj i hu hv matchE.symm)

end Canvas
end


end PEqualNP.Outside.L_lib_2952_aux

open PEqualNP.Outside.L_lib_2952_aux

theorem PEqualNP.Outside.L_lib_2952 : (∀ n k : Nat, n ≤ 2^k →
  let H := Fin n
  let E := Fin 3 × H × H
  let T := H × H × H
  let W := Fin (2 + max (3*k) (2*k+3)) → Fin 3
  let r := 2*k+1
  let C := 2^(r+1)
  let M := 3*n*n
  let xy := fun u : T => ((0 : Fin 3),u.1,u.2.1)
  let yz := fun u : T => ((1 : Fin 3),u.2.1,u.2.2)
  let zx := fun u : T => ((2 : Fin 3),u.2.2,u.1)
  ∃ label : (Bool × E) ⊕ Fin C → W, Function.Injective label ∧
    ∀ (G : Finset E) (t : Nat), t ≤ M →
      let A := (Finset.univ.image (fun e : E => label (.inl (decide (e ∈ G),e)))) ∪
        ((Finset.univ.filter (fun j : Fin C => j.val < C-M+t)).image
          (fun j => label (.inr j)))
      (∃ pack : Finset T, t ≤ pack.card ∧
        (∀ u ∈ pack, xy u ∈ G ∧ yz u ∈ G ∧ zx u ∈ G) ∧
        Set.InjOn xy (↑pack) ∧ Set.InjOn yz (↑pack) ∧ Set.InjOn zx (↑pack)) ↔
      ∃ bank : Fin (2^r) → Finset W,
        (∀ w, w ∈ A ↔ ∃ j, w ∈ bank j) ∧
        ∀ j i, (∀ u ∈ bank j, ∀ v ∈ bank j, u i = v i) ∨
          (∀ u ∈ bank j, ∀ v ∈ bank j, u i = v i → u = v)) := by
  intro n k hn
  classical
  let m := max (3*k) (2*k+3)
  let b := 2^(2*k+1)
  let c := 2^(2*k+1+1)
  have pow2 : 2^(2*k) = (2^k)^2 := by rw [Nat.mul_comm 2 k, pow_mul]
  have hc : c = 2*b := by simp [c,b,pow_succ,Nat.mul_comm]
  have ns := Nat.mul_le_mul hn hn
  have big : 3*n*n+c ≤ 2^(2*k+3) := by
    simp only [c,pow_succ,pow2]
    nlinarith
  have cm : 3*n*n ≤ c := by
    dsimp [c]
    rw [pow_succ,pow_succ,pow2]
    nlinarith
  let g : Canvas n k m c (Fin (2+m)) := {
    coord := finSumFinEquiv.symm
    frame := embedOfCard _ _ (by simp [m])
    name := embedOfCard _ _ (by simpa using hn)
    code := embedOfCard _ _ (by
      simpa [Edge,Nat.mul_assoc] using big.trans (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right (3*k) (2*k+3)))) }
  refine ⟨g.label,g.label_inj,?_⟩
  intro G t ht
  let q := c-3*n*n+t
  have hq : q ≤ c := by dsimp [q]; omega
  have sz : (g.active G q).card = 2*b+t := by
    rw [g.active_card _ _ hq]
    dsimp [q]
    omega
  intro A
  change _ ↔ Cover A b
  have agree : A = g.active G q := by
    ext w
    simp [A,Canvas.active,q,c]
  rw [agree]
  constructor
  · rintro ⟨P,hP,edges,inj0,inj1,inj2⟩
    apply cover_of_pack g.block g.block_size g.block_good b _ P
    · apply g.placed_iff.mpr
      exact ⟨fun u hu i => by fin_cases i <;> first | exact (edges u hu).1 | exact (edges u hu).2.1 | exact (edges u hu).2.2,
        fun i => by fin_cases i <;> assumption⟩
    · omega
  · intro h
    obtain ⟨P,p,hP⟩ := pack_of_cover g.block g.block_size b _ h (by
      intro S sub ok three
      obtain ⟨u,hu⟩ := g.classify ok three (fun w hw => g.active_range (sub hw))
      refine ⟨u,?_⟩
      intro w hw
      obtain ⟨i,rfl⟩ := g.block_mem.mp hw
      exact hu i)
    obtain ⟨edges,inj⟩ := g.placed_iff.mp p
    exact ⟨P,by omega,fun u hu => ⟨edges u hu 0,edges u hu 1,edges u hu 2⟩,inj 0,inj 1,inj 2⟩
