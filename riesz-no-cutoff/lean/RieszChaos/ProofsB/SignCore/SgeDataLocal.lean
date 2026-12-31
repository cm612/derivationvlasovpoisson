module

public import RieszChaos.ProofsB.SignCore.SgeEndpointPackage
public import RieszChaos.ProofsB.SignCore.SgeTrialSufficient

/-! # Trial instantiation of the endpoint criterion -/
@[expose] public section
namespace RieszChaos.ProofsB
open Filter
open scoped ContDiff Topology

theorem sge_data_local {D : CutTrial} {r m n M N₁ : ℕ} (hr : r ≤ 64) (hm : 1 ≤ m)
    {κ δ δ₀ : ℝ} (hκ : 0 < κ) (hs : κ ≤ predictionKappa) (hδ : 0 < δ)
    (hn : ∀ p : SgmPar D r N₁, ∀ x ∈ sgmU (2 * δ) δ₀ p,
      sgmZ p x ∈ cut_tri_good_marks D p.s p.N δ₀ ∧
      SgwEdge (sgmW₀ κ p x) ((p.N:ℝ)^(-κ)))
    (hy : ∀ p : SgmPar D r N₁, ContDiffOn ℝ ∞ (sgmY n p) (sgmU (2 * δ) δ₀ p))
    {B : ℝ} (hB : 0 ≤ B)
    (hc : SgeEndpointCap (sgmU (D := D) (r := r) (N₀ := N₁) (2 * δ) δ₀) (sgmW κ m)
      (sgmY n) (fun p => (p.N:ℝ)^(-(κ/2))) (3*(M+1)+1) B)
    {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ p : SgmPar D r N₁, ∀ x ∈ sgmU (2 * δ) δ₀ p, ∀ e,
      |(sgqDiag (sgmA n p x) e).det - 1| ≤ 1/2)
    (ht : ∀ p : SgmPar D r N₁, ∀ x ∈ sgmU (2 * δ) δ₀ p, ∀ e,
      |(sgqDiag (sgmA n p x) e).det - 1| ≤ K * (p.N:ℝ)^(-1000:ℝ))
    (hρ : ∀ N₀, (∀ p : SgmPar D r N₀, ∀ x ∈ sgmU δ δ₀ p,
      sgmZ p x ∈ cut_tri_good_marks D p.s p.N δ₀) →
      (∀ p : SgmPar D r N₀, ContDiffOn ℝ ∞ (sgmL p) (sgmU δ δ₀ p)) ∧
      (∀ c : Fin r × SgmK, SgeJets (sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀)
        (sgmW κ m) (sgmBeta κ) M {c.1} (fun p => sgqPd c (sgmL p)))) :
    ∃ N₀ : ℕ, (∀ p : SgmPar D r N₀, ContDiffOn ℝ ∞ (sgmY n p) (sgmU δ δ₀ p)) ∧
      SgqData M (sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀) (sgmW κ m) (sgmBeta κ)
        (sgmA n) sgmL := by
  obtain ⟨N₂,hl,hw,hf⟩ := ((eventually_ge_atTop N₁).and
    ((sge_trial_weight D r m hκ (2 * δ) δ₀).and
    (sge_trial_sufficient D hr hm hκ hs))).exists
  let f := fun p : SgmPar D r N₂ => sgeRestrict p hl
  let V := sgmU (D := D) (r := r) (N₀ := N₂) (2 * δ) δ₀
  let g := fun k : ℕ => (k:ℝ)^(-(κ/2))
  have hgl : Tendsto g atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < κ/2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg (p : SgmPar D r N₂) : g p.N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.hN.2) (by linarith)
  have hE (p) (x) (hx : x ∈ V p) := (hn (f p) x hx).2
  have hW := hw hE
  have hf' (p) (x) (hx : x ∈ V p) := hf p x (hE p x hx)
  have hb (p : SgmPar D r N₂) : 0 ≤ sgmBeta κ p ∧ sgmBeta κ p ≤ 1 :=
    ⟨(Real.rpow_nonneg (Nat.cast_nonneg p.N) _).trans
      (sge_beta_bounds D.hrow p.hN.2 hκ.le hs).1, (sge_beta_bounds D.hrow p.hN.2 hκ.le hs).2⟩
  have cap : SgeEndpointCap V (sgmW κ m) (sgmY n) (fun p => g p.N) (3*(M+1)+1) B :=
    fun p => hc (f p)
  obtain ⟨N₃,hdata⟩ := SgeEndpointCap.package (M := M) (fun p : SgmPar D r N₂ => p.N)
    (sgmBeta κ) g cap hW hg hgl hB (fun p => hy (f p)) hK
    (sq_nonneg (sgeHullCost (Fin r))) hδ
    (fun p => hd (f p)) (fun p => ht (f p)) (fun p x hx => (hf' p x hx).1)
    (fun p x hx => (hf' p x hx).2.1) hb (fun p x hx => (hf' p x hx).2.2)
  obtain ⟨N₀,h₂,h₃,hwu⟩ := ((eventually_ge_atTop N₂).and
    ((eventually_ge_atTop N₃).and (sge_trial_weight D r m hκ δ δ₀))).exists
  let u := fun p : SgmPar D r N₀ => sgeRestrict p h₂
  have hgood (p : SgmPar D r N₀) (x) (hx : x ∈ sgmU δ δ₀ p) :=
    hn (f (u p)) x (sge_trial_ball p hx (Metric.mem_closedBall_self hδ.le))
  obtain ⟨hs',hρ'⟩ := hρ N₀ (fun p x hx => (hgood p x hx).1)
  exact ⟨N₀, hdata u (fun p => h₃.trans p.hN.1) (sgmU δ δ₀)
    (fun p _ hx => sge_trial_ball p hx) (hwu (fun p x hx => (hgood p x hx).2))
    sgmL hs' hρ'⟩

#print axioms sge_data_local
end RieszChaos.ProofsB
