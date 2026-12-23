module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Cuts of a simple graph

* `SimpleGraph.connected_iff_forall_exists_adj`: a graph is connected when an edge leaves each proper
  nonempty set of vertices.
* `SimpleGraph.card_connectedComponent_eq_two_iff`: a graph with no edge between `X` and `Xᶜ` has two
  components when any two vertices of `X`, and any two of `Xᶜ`, are joined by a walk.
* `SimpleGraph.Walk.even_countP_crosses_iff`: a walk crosses `X` an even number of times when its ends are
  on the same side, and in particular a closed walk does. -/

@[expose] public section

universe u

variable {V : Type u}

/-- The pair `e` has an element in `X` and one outside `X`. -/
def Sym2.Crosses (X : Set V) (e : Sym2 V) : Prop := ∃ x ∈ X, ∃ y ∈ Xᶜ, e = s(x, y)

theorem Sym2.crosses_mk {X : Set V} {a b : V} : Sym2.Crosses X s(a, b) ↔ ¬ (a ∈ X ↔ b ∈ X) := by
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h => hy (h.1 hx)
    · exact fun h => hy (h.2 hx)
  · intro h
    by_cases ha : a ∈ X
    · exact ⟨a, ha, b, fun hb => h ⟨fun _ => hb, fun _ => ha⟩, rfl⟩
    · refine ⟨b, ?_, a, ha, Sym2.eq_swap⟩
      by_contra hb
      exact h ⟨fun h => absurd h ha, fun h => absurd h hb⟩

theorem Sym2.crosses_compl {X : Set V} {e : Sym2 V} : Sym2.Crosses Xᶜ e ↔ Sym2.Crosses X e := by
  induction e using Sym2.ind with
  | h a b => simp only [Sym2.crosses_mk, Set.mem_compl_iff, not_iff_not]

namespace SimpleGraph

variable {G : SimpleGraph V}

/-- A walk from a vertex of `X` to a vertex outside `X` contains an edge that leaves `X`. -/
theorem Reachable.exists_adj_of_mem_of_notMem {u v : V} (h : G.Reachable u v) {X : Set V} (hu : u ∈ X)
    (hv : v ∉ X) : ∃ x ∈ X, ∃ y ∈ Xᶜ, G.Adj x y := by
  obtain ⟨p⟩ := h
  obtain ⟨d, -, h₁, h₂⟩ := p.exists_boundary_dart X hu hv
  exact ⟨_, h₁, _, h₂, d.adj⟩

/-- A graph is connected when it has a vertex and an edge leaves each proper nonempty set of vertices. -/
theorem connected_iff_forall_exists_adj :
    G.Connected ↔ Nonempty V ∧ ∀ X : Set V, X.Nonempty → Xᶜ.Nonempty → ∃ x ∈ X, ∃ y ∈ Xᶜ, G.Adj x y := by
  constructor
  · rintro h
    refine ⟨h.nonempty, ?_⟩
    rintro X ⟨x, hx⟩ ⟨y, hy⟩
    exact (h.preconnected x y).exists_adj_of_mem_of_notMem hx hy
  · rintro ⟨hne, h⟩
    refine { preconnected := fun u v => ?_, nonempty := hne }
    by_contra huv
    obtain ⟨x, hx, y, hy, hxy⟩ := h {z | G.Reachable u z} ⟨u, Reachable.refl u⟩ ⟨v, huv⟩
    exact hy (Reachable.trans hx hxy.reachable)

/-- A graph with no edge between `X` and `Xᶜ`, both nonempty, has exactly two connected components when
the vertices of each of the two sets are joined by walks. -/
theorem card_connectedComponent_eq_two_iff {X : Set V} (hX : X.Nonempty) (hXc : Xᶜ.Nonempty)
    (h : ∀ x ∈ X, ∀ y ∈ Xᶜ, ¬ G.Adj x y) :
    Nat.card G.ConnectedComponent = 2 ↔
      (∀ x ∈ X, ∀ y ∈ X, G.Reachable x y) ∧ ∀ x ∈ Xᶜ, ∀ y ∈ Xᶜ, G.Reachable x y := by
  have hsep : ∀ x ∈ X, ∀ y ∈ Xᶜ, ¬ G.Reachable x y := fun x hx y hy hr => by
    obtain ⟨a, ha, b, hb, hab⟩ := hr.exists_adj_of_mem_of_notMem hx hy
    exact h a ha b hb hab
  rw [Nat.card_eq_two_iff]
  constructor
  · rintro ⟨C, D, -, hCD⟩
    have key : ∀ a b c : V, ¬ G.Reachable a c → ¬ G.Reachable b c → G.Reachable a b := by
      intro a b c hac hbc
      have ha : G.connectedComponentMk a ∈ ({C, D} : Set _) := hCD ▸ Set.mem_univ _
      have hb : G.connectedComponentMk b ∈ ({C, D} : Set _) := hCD ▸ Set.mem_univ _
      have hc : G.connectedComponentMk c ∈ ({C, D} : Set _) := hCD ▸ Set.mem_univ _
      rw [← ConnectedComponent.eq] at hac hbc ⊢
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
      grind
    obtain ⟨x₀, hx₀⟩ := hX
    obtain ⟨y₀, hy₀⟩ := hXc
    exact ⟨fun x hx y hy => key x y y₀ (hsep x hx y₀ hy₀) (hsep y hy y₀ hy₀),
      fun x hx y hy => key x y x₀ (fun h => hsep x₀ hx₀ x hx h.symm) fun h => hsep x₀ hx₀ y hy h.symm⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨x₀, hx₀⟩ := hX
    obtain ⟨y₀, hy₀⟩ := hXc
    refine ⟨G.connectedComponentMk x₀, G.connectedComponentMk y₀, fun h => ?_, ?_⟩
    · exact hsep x₀ hx₀ y₀ hy₀ (ConnectedComponent.eq.1 h)
    · refine Set.eq_univ_of_forall fun C => ?_
      induction C using ConnectedComponent.ind with
      | h z =>
        by_cases hz : z ∈ X
        · exact Or.inl (ConnectedComponent.eq.2 (h₁ z hz x₀ hx₀))
        · exact Or.inr (ConnectedComponent.eq.2 (h₂ z hz y₀ hy₀))

open Classical in
/-- A walk crosses `X` an even number of times exactly when its ends are on the same side of `X`. -/
theorem Walk.even_countP_crosses_iff (X : Set V) {u v : V} (p : G.Walk u v) :
    Even (p.edges.countP fun e => Sym2.Crosses X e) ↔ (u ∈ X ↔ v ∈ X) := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    rw [Walk.edges_cons, List.countP_cons]
    by_cases hc : Sym2.Crosses X s(u, w)
    · rw [ite_eq_left (by simpa using hc), Nat.even_add_one, ih]
      rw [Sym2.crosses_mk] at hc
      tauto
    · rw [ite_eq_right (by simpa using hc), add_zero, ih]
      rw [Sym2.crosses_mk, not_not] at hc
      tauto

/-- A simple cycle that contains one edge that crosses `X` contains another one. -/
theorem Walk.IsCycle.exists_other_crosses {u : V} {C : G.Walk u u} (hC : C.IsCycle) {X : Set V}
    {e : Sym2 V} (he : e ∈ C.edges) (hX : Sym2.Crosses X e) :
    ∃ f ∈ C.edges, f ≠ e ∧ Sym2.Crosses X f := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : C.edges.countP (fun f => Sym2.Crosses X f) = C.edges.countP (fun f => f = e) := by
    refine List.countP_congr fun f hf => ?_
    simp only [decide_eq_true_eq]
    exact ⟨fun h => by_contra fun hne => hcon f hf hne h, fun h => h ▸ hX⟩
  have h2 : C.edges.countP (fun f => f = e) = 1 := by
    have := List.count_eq_one_of_mem hC.isTrail.edges_nodup he
    rw [← this, List.count]
    refine List.countP_congr fun f _ => ?_
    simp
  have h3 := (C.even_countP_crosses_iff X).2 Iff.rfl
  rw [h1, h2] at h3
  exact absurd h3 (by decide)

end SimpleGraph
