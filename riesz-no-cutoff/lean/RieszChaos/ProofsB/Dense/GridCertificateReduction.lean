module

public import RieszChaos.ProofsB.Dense.LocalGridConstruction
public import RieszChaos.ProofsB.Dense.SupportedPositiveBlocks

/-! # The sparse support and posterior mesh no longer belong to the missing input -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology

/-- Analytic inputs on the actual single grid series. Only the
parameter-differentiated Fisher block and its positive exponent are
left here; the parameter law, support, count and mesh bounds are fixed. -/
def DenseGridAnalyticInput {A R : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {D : ℝ} (G : DenseLocalGridConstruction A R u V₀ k r D)
    (T c C : ℝ) (O : Set ℝ) (X : CbSmoothProfile→FixedDatumRaw) : Prop :=
  let ell (j : ℕ) := Fintype.card {z // z∈tbCentres R (G.m j)}
  ∃ cI Cstar : ℝ,0<cI ∧ 0<Cstar ∧ ∀ t∈O∪Ioc (0:ℝ) T, ∀ᶠ j in atTop,
    ∀ choice : FixedQChoice,
      Nonempty (DensePositiveBlockCertificate j (G.m j) 6 (G.s j) (k (G.s j))
        (G.a j) T t c C Cstar (cI*t*Real.log (G.m j:ℝ)) choice
        (fun p=>denseCanonicalDatum (X (u+G.perturb p)))
        (Measure.infinitePi fun l : {l : ℕ // l≠j} =>
          uniformParameterMeasure (G.a l.1) (ell l.1)))

/-- Convert the exact local grid and its analytic certificate into the
input for the checked dense category and random-perturbation assembly. -/
theorem dense_supported_positive_of_grid {A R : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {D : ℝ} (G : DenseLocalGridConstruction A R u V₀ k r D)
    {T c C : ℝ} {O : Set ℝ} {X : CbSmoothProfile→FixedDatumRaw} (hR : 0≤R)
    (hC : (2*R+5)^6≤C) (hfrac : Tendsto (fun N : ℕ=>posteriorP N (k N)) atTop (𝓝 1))
    (h : DenseGridAnalyticInput G T c C O X) :
    Nonempty (DenseSupportedPositiveBlocks A T k r O X u V₀ c C) := by
  obtain ⟨cI,Cstar,hcI,hCstar,hcert⟩ := h
  refine ⟨⟨G.V,G.openV,G.zeroV,G.subV,
    (fun v hv=>(show cbNorm16 (u+v)<A from G.stays v hv).trans (by linarith)),
    fun j=>Fintype.card {z // z∈tbCentres R (G.m j)},G.a,G.apos,G.perturb,
    G.continuous_perturb,G.perturb_mem,G.s,G.m,G.hs,
    fun j=>(G.population j).2.1,fun j=>(G.population j).2.2,
    fun j=>(G.mesh j).2.2.2,cI,Cstar,hcI,hCstar,?_,hcert⟩⟩
  have hp := (hfrac.comp G.hs.tendsto_atTop).eventually
    (lt_mem_nhds (show (1/2:ℝ)<1 by norm_num))
  filter_upwards [hp] with j hj
  refine ⟨G.hm j,(G.mesh j).1,?_,(G.mesh j).2.1,hj.le⟩
  rw [card_tbCen]
  exact (tb_centres_card hR ((by omega : 1≤2).trans (G.hm j))).trans
    (mul_le_mul_of_nonneg_right hC (by positivity))

end RieszChaos.ProofsB
