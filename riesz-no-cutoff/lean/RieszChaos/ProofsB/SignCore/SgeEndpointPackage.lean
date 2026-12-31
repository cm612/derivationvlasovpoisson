module

public import RieszChaos.ProofsB.SignCore.SgeEndpointVolume

/-! # Endpoint criterion after restriction to a smaller neighbourhood -/
@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric Filter
open scoped ContDiff Topology

variable {ι κ P : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {V : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
  {Y : P → (ι × κ → ℝ) → ι × κ → ℝ} {M : ℕ} {B : ℝ}

theorem SgeEndpointCap.package (N : P → ℕ) (β : P → ℝ) (g : ℕ → ℝ)
    (h : SgeEndpointCap V W Y (g ∘ N) (3*(M+1)+1) B)
    (w : SgqWeight V W) (hg : ∀ p, g (N p) ≤ 1) (hlim : Tendsto g atTop (𝓝 0))
    (hB : 0 ≤ B) (hy : ∀ p, ContDiffOn ℝ ∞ (Y p) (V p))
    {K L R : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hR : 0 < R)
    (hd : ∀ p, ∀ x ∈ V p, ∀ e, |(sgqDiag (sgeJac (Y p) x) e).det - 1| ≤ 1/2)
    (ht : ∀ p, ∀ x ∈ V p, ∀ e, |(sgqDiag (sgeJac (Y p) x) e).det - 1| ≤
      K * (N p:ℝ)^(-1000:ℝ))
    (hp : ∀ p, ∀ x ∈ V p, ∀ i j, 0 < W p {i,j} x)
    (hm : ∀ p, ∀ x ∈ V p, ∀ i j k, W p {i,j} x * W p {j,k} x ≤ L * W p {i,k} x)
    (hb : ∀ p, 0 ≤ β p ∧ β p ≤ 1)
    (hw : ∀ p, ∀ x ∈ V p, ∀ i E, (N p:ℝ)^(-500:ℝ) ≤ β p * W p (insert i E) x) :
    ∃ n : ℕ, ∀ {Q : Type} (f : Q → P), (∀ q, n ≤ N (f q)) →
      ∀ (U : Q → Set (ι × κ → ℝ)), (∀ q, ∀ x ∈ U q, closedBall x R ⊆ V (f q)) →
      SgqWeight U (W ∘ f) →
      ∀ (l : Q → (ι × κ → ℝ) → ℝ), (∀ q, ContDiffOn ℝ ∞ (l q) (U q)) →
      (∀ c : ι × κ, SgeJets U (W ∘ f) (β ∘ f) M {c.1} (fun q => sgqPd c (l q))) →
      (∀ q, ContDiffOn ℝ ∞ (Y (f q)) (U q)) ∧
      SgqData M U (W ∘ f) (β ∘ f) (fun q => sgeJac (Y (f q))) l := by
  choose n hn using fun e => h.volume w hg hB hy N hK hR e
    (fun p x hx => hd p x hx e) (fun p x hx => ht p x hx e)
  obtain ⟨A,hA,ha⟩ := h.entry w hg hB hy
  obtain ⟨ε,hε,hq⟩ := sge_data_positive ι κ (show 0 ≤ max A L from le_max_of_le_left hA)
  have h₀ : Tendsto (fun m => B * g m) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul B
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (h₀.eventually_lt_const hε)
  refine ⟨max n₀ (Finset.univ.sup n),?_⟩
  intro Q f hf U hu wu l hl hρ
  have hi (q) (x) (hx : x ∈ U q) : x ∈ V (f q) := hu q x hx (mem_closedBall_self hR.le)
  have hy' (q) := (hy (f q)).mono (show U q ⊆ V (f q) from fun _ hx => hi q _ hx)
  have h' : SgeEndpointCap U (W ∘ f) (Y ∘ f) ((g ∘ N) ∘ f) (3*(M+1)+1) B :=
    fun q x hx => h (f q) x (hi q x hx)
  refine ⟨hy', hq (Y := Y ∘ f) wu (fun q x hx => hp (f q) x (hi q x hx)) ?_
    (fun q => hb (f q)) hy' (h'.jets wu (fun q => hg (f q)) hB hy' (by omega))
    (fun q x hx => hd (f q) x (hi q x hx)) ?_ ?_ ?_ hl hρ⟩
  · intro q x hx i j k
    exact (hm _ x (hi q x hx) i j k).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (w.nonneg _ _ _))
  · intro q x hx e a b
    have hax := ha 0 (by omega) Fin.elim0 _ x (hi q x hx) (e,a) (e,b)
    have ha' : |sgeJac (Y (f q)) x (e,a) (e,b)| ≤ A := by simpa using hax
    exact ha'.trans (le_max_left _ _)
  · intro q x hx i j hij
    exact (h.off (by omega) _ x (hi q x hx) i j hij).trans
      (mul_le_mul_of_nonneg_right (h₀ _ (le_trans (le_max_left _ _) (hf q))).le
        (w.nonneg _ _ _))
  · intro e
    exact hn e f (fun q => (Finset.le_sup (f := n) (Finset.mem_univ e)).trans
      ((le_max_right _ _).trans (hf q))) U hu (β ∘ f)
        (fun q x hx => hw _ x (hi q x hx) e)

#print axioms SgeEndpointCap.package
end RieszChaos.ProofsB
