module

public import RieszChaos.ProofsB.SignCore.SgeEndpointCap
public import RieszChaos.ProofsB.SignCore.SgeVolumePower

/-! # Diagonal logarithm in the weighted jet class after increasing the particle threshold -/
@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric
open scoped ContDiff

variable {ι κ P : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {V : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
  {Y : P → (ι × κ → ℝ) → ι × κ → ℝ} {g : P → ℝ} {M : ℕ} {B : ℝ}

theorem SgeEndpointCap.volume (h : SgeEndpointCap V W Y g (3*M+1) B)
    (w : SgqWeight V W) (hg : ∀ p, g p ≤ 1) (hB : 0 ≤ B)
    (hy : ∀ p, ContDiffOn ℝ ∞ (Y p) (V p)) (N : P → ℕ)
    {K : ℝ} (hK : 0 ≤ K) {R : ℝ} (hR : 0 < R) (e : ι)
    (hd : ∀ p, ∀ x ∈ V p, |(sgqDiag (sgeJac (Y p) x) e).det - 1| ≤ 1/2)
    (ht : ∀ p, ∀ x ∈ V p, |(sgqDiag (sgeJac (Y p) x) e).det - 1| ≤
      K * (N p:ℝ)^(-1000:ℝ)) :
    ∃ n : ℕ, ∀ {Q : Type} (f : Q → P), (∀ q, n ≤ N (f q)) →
      ∀ (U : Q → Set (ι × κ → ℝ)), (∀ q, ∀ x ∈ U q, closedBall x R ⊆ V (f q)) →
      ∀ β : Q → ℝ, (∀ q, ∀ x ∈ U q, ∀ E : Finset ι,
        (N (f q):ℝ)^(-500:ℝ) ≤ β q * W (f q) (insert e E) x) →
      SgeJets U (W ∘ f) β M {e} (fun q x => Real.log (sgqDiag (sgeJac (Y (f q)) x) e).det) := by
  obtain ⟨L,hL,hl⟩ := h.entry w hg hB hy
  let F := fun p x (i : κ × κ) => sgeJac (Y p) x (e,i.1) (e,i.2)
  have hf (p) (i : κ × κ) : ContDiffOn ℝ ∞ (fun x => F p x i) (V p) :=
    (sge_positive_jets_pd w.isOpen
      (h.jets w hg hB hy (M := 0+1) (by omega) (e,i.1)) (e,i.2)).1 p
  obtain ⟨hs,C,hC,hc⟩ := sge_log_jet_cap w.isOpen e (F := F) hL (3*M) hf hd
    (fun m hm a p x hx i => hl m (by omega) a p x hx (e,i.1) (e,i.2))
  let A := max (2*K) C
  have hA : 0 ≤ A := le_max_of_le_right hC
  obtain ⟨n,hn⟩ := sge_volume_power ι κ M hA hR
  refine ⟨n,?_⟩
  intro Q f he U hu β hw
  refine hn (N ∘ f) he U (V ∘ f) (fun q => w.isOpen _) hu (W ∘ f) β e hw
    (fun q => sgeLogFn ∘ F (f q)) (fun q => hs _) ?_ ?_
  · intro q x hx
    have hlog := sge_log_near_one (hd (f q) x hx) (ht (f q) x hx)
    rw [← mul_assoc] at hlog
    exact hlog.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · intro j hj hm q x hx a
    exact (hc j hj hm a (f q) x hx).trans (le_max_right _ _)

#print axioms SgeEndpointCap.volume
end RieszChaos.ProofsB
