module
public import ChaosF.Section5.Proofs.FutureInternalActualIncidence

@[expose] public section
namespace ChaosF.Proofs
open Set Finset
namespace FutureActualData
variable {E : Env} {N : ℕ} {I : Step N} {back : Bool} {Z : Config N}
variable {pad Cf cf r Λ : ℝ} {S₀ S : Finset (Fin N)}

def binEdge (E : Env) (I : Step N) (back : Bool) (Z : Config N) (k l : ℕ) (i j : Fin N) : Prop :=
  I.pr E back (Z i) (Z j)≤futureBinY N k ∧ futureBinY N k≤2*I.pr E back (Z i) (Z j) ∧
  2*I.pu E back (Z i) (Z j)≤futureBinU N l ∧ futureBinU N l≤4*I.pu E back (Z i) (Z j)

/-- Every actual near edge fits a valid upper bin. -/
theorem edge_cover (h : FutureActualData E I back Z pad Cf cf r Λ S₀ S) {K : ℕ}
    (hCover : ∀ x : ℝ,(N:ℝ)⁻¹≤x → x≤4*logScale N^2 → ∃ k<K,x≤futureBinY N k ∧ futureBinY N k≤2*x)
    (i j : Fin N) (hi : i∈S₀) (hj : j∈S₀) (hn : near E I back Z i j) :
    ∃ k l : Fin K,binEdge E I back Z k l i j ∧
      futureBinU N l≤20*logScale N^2 ∧ futureBinY N k≤scH N*futureBinU N l := by
  obtain ⟨hy,hyh,hu,huV,hyu⟩ := h.price_bounds i j hi hj hn
  obtain ⟨k,l,h₁,h₂,h₃,h₄,h₅,h₆⟩ := future_bin_select h.Nlarge hCover
    (I.pr E back (Z i) (Z j)) (I.pu E back (Z i) (Z j)) hy hyh hu huV hyu
  exact ⟨k,l,⟨h₁,h₂,h₃,h₄⟩,h₅,h₆⟩

theorem first_cover (h : FutureActualData E I back Z pad Cf cf r Λ S₀ S) {K : ℕ}
    (hCover : ∀ x : ℝ,(N:ℝ)⁻¹≤x → x≤4*logScale N^2 → ∃ k<K,x≤futureBinY N k ∧ futureBinY N k≤2*x)
    (q : FutureQuad N) (hq : q∈futureFirstSet S₀ S (near E I back Z) (hit E I back Z r)) :
    ∃ p : FutureBinIdx K,FutureBinValid N K p ∧ binEdge E I back Z p.1 p.2.1 q.1 q.2.2.1 := by
  obtain ⟨hi,hj,hij,hk,hik,hkl,hn,hhit⟩ := (future_first_set_mem _ _ _ _ _).mp hq
  obtain ⟨k,l,he,hu,hy⟩ := h.edge_cover hCover _ _ (h.sub hi) hk hn
  exact ⟨(k,l,k,l,false),⟨hu,hu,hy,hy⟩,he⟩

theorem wedge_cover (h : FutureActualData E I back Z pad Cf cf r Λ S₀ S) {K : ℕ}
    (hCover : ∀ x : ℝ,(N:ℝ)⁻¹≤x → x≤4*logScale N^2 → ∃ k<K,x≤futureBinY N k ∧ futureBinY N k≤2*x)
    (dir : Bool) (q : FutureQuad N)
    (hq : q∈futureWedgeSet S₀ S (near E I back Z) (close E I back Z) (hit E I back Z r) dir) :
    ∃ p : FutureBinIdx K,FutureBinValid N K p ∧ p.2.2.2.2=dir ∧ binEdge E I back Z p.1 p.2.1 q.1 q.2.2.1 ∧
      binEdge E I back Z p.2.2.1 p.2.2.2.1 (if dir then q.2.2.1 else q.1) q.2.2.2 := by
  obtain ⟨hi,hj,hij,hk,hik,hl,hil,hkl,hn,hc,hhit⟩ := (future_wedge_set_mem _ _ _ _ _ _ _).mp hq
  obtain ⟨k,l,he,hu,hy⟩ := h.edge_cover hCover _ _ (h.sub hi) hk hn
  have ha : (if dir then q.2.2.1 else q.1)∈S₀ := by cases dir; exact h.sub hi; exact hk
  obtain ⟨k',l',he',hu',hy'⟩ := h.edge_cover hCover _ _ ha hl (h.close_near _ _ hc)
  exact ⟨(k,l,k',l',dir),⟨hu,hu',hy,hy'⟩,rfl,he,he'⟩
end FutureActualData
end ChaosF.Proofs
