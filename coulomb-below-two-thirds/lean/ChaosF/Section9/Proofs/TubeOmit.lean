module
public import ChaosF.Section9.Proofs.TubeGrid

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal
open ChaosF S3 VisitTest

/-- The longer reference catalogue, with its small-mass estimate as input.
The deletion budget is independent of the polynomial degree and the mass
constant; the latter affects only the threshold in N. -/
theorem tube_omit {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    {H a Cv : ℝ} (ha : 0 < a) (hCv : 0 < Cv) {N m : ℕ} (hN : 2 ≤ N)
    (hH1 : 3*H ≤ 1) (hHpad : 3*H < pad) (hHg : max 1 Cf*(3*H) ≤ 1/21) (hH0 : 0 ≤ H)
    (hdN : ((81*m+163:ℕ):ℝ) ≤ logScale N) (hCvN : 9+16384*Cv ≤ logScale N)
    (μ : Measure Phase) [IsProbabilityMeasure μ]
    (hmass : ∀ τ, TubeGridOk φ t₀ H τ →
      μ {z | ∃ u, τ.Hit φ t₀ 17 u z} ≤ ENNReal.ofReal (Cv * τ.mean)) :
    ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
      ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card:ℝ) ≤ (2*a+2)*likelihoodScale N ∧
      ∀ τ z, TubeGridOk φ t₀ H τ → τ.path = (fun u => ref φ t₀ u z) → ‖z‖ ≤ (N:ℝ)^m →
        ((N:ℝ)^m)⁻¹ ≤ τ.B → τ.B ≤ (N:ℝ)^m → ((N:ℝ)^m)⁻¹ ≤ τ.U → τ.U ≤ (N:ℝ)^m →
        ((live O fun j => ∃ u, τ.Hit φ t₀ 16 u (Z j)).card:ℝ) ≤ logScale N^5*(1+N*τ.mean) := by
  classical
  let Gam := s9TubeGrid φ t₀ H N m
  let S := fun σ : ↥Gam => {z | ∃ u, σ.1.Hit φ t₀ 17 u z}
  let q := fun σ : ↥Gam => Cv*σ.1.mean
  let b := fun σ : ↥Gam => ⌈8*logScale N^4*(1+(N:ℝ)*q σ)⌉₊
  have hL := vc_L_ge_one hN
  have hL4 : 1 ≤ logScale N^4 := one_le_pow₀ hL
  have hNn : 0 ≤ (N:ℝ) := by positivity
  have hOk (σ : ↥Gam) : TubeGridOk φ t₀ H σ.1 := (Finset.mem_filter.mp σ.2).2
  have hmean (σ : ↥Gam) : 0 ≤ σ.1.mean :=
    vp_mean_nonneg _ ((div_pos (hOk σ).Bpos (hOk σ).Upos).le.trans (hOk σ).mesh) (hOk σ).Upos.le
  have hq (σ : ↥Gam) : 0 ≤ q σ := mul_nonneg hCv.le (hmean σ)
  have hqN (σ : ↥Gam) : 0 ≤ (N:ℝ)*q σ := mul_nonneg hNn (hq σ)
  have hx (σ : ↥Gam) : 0 < 8*logScale N^4*(1+(N:ℝ)*q σ) := by
    exact mul_pos (by positivity) (by linarith [hqN σ])
  have hbge (σ : ↥Gam) : 8*logScale N^4 ≤ (b σ:ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    exact le_mul_of_one_le_right (by positivity) (by linarith [hqN σ])
  have hbq (σ : ↥Gam) : Real.exp 2*((N:ℝ)*q σ) ≤ (b σ:ℝ) := by
    calc
      _ ≤ 8*((N:ℝ)*q σ) := mul_le_mul_of_nonneg_right vc_exp2_le (hqN σ)
      _ ≤ 8*logScale N^4*(1+(N:ℝ)*q σ) := by
        have := mul_le_mul_of_nonneg_right hL4 (show 0 ≤ 1+(N:ℝ)*q σ by linarith [hqN σ])
        nlinarith [hqN σ]
      _ ≤ _ := Nat.le_ceil _
  have hsum := vc_sum_bound N (81*m+163) hN b hbge (s9TubeGrid_card φ t₀ H N m hN) (by omega) hdN
  obtain ⟨G,hGm,hGbd,hGvis⟩ := vc_abstract_counts N μ S q b ((2*a+2)*likelihoodScale N)
    hq (fun σ => hmass σ.1 (hOk σ)) (fun σ => Nat.ceil_pos.2 (hx σ)) hbq hsum
  have hp : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by unfold eta; norm_num)
  refine ⟨G,⟨hGm,?_⟩,?_⟩
  · rw [one_mul]
    apply hGbd.trans
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  intro Z hZ
  obtain ⟨O,hOc,hcount⟩ := hGvis Z hZ
  refine ⟨O,hOc.le,?_⟩
  intro τ z hτ hpath hz hBl hBu hUl hUu
  obtain ⟨σ,hσ,hHit,hl1,hl2,hb1,hb2,hu1,hu2⟩ := tube_disc_ref hf hφ ht hN
    (K:=16) (by norm_num) hH1 hHpad hHg hH0 τ z hz hpath hτ ⟨hBl,hBu⟩ ⟨hUl,hUu⟩
  let idx : ↥Gam := ⟨σ,hσ⟩
  have hsub : live O (fun j => ∃ u, τ.Hit φ t₀ 16 u (Z j)) ⊆
      Finset.univ.filter (fun j => j ∉ O ∧ Z j ∈ S idx) := by
    intro j hj
    unfold live at hj
    rw [Finset.mem_filter] at hj ⊢
    obtain ⟨_,hjO,u,hu⟩ := hj
    refine ⟨Finset.mem_univ _,hjO,u,?_⟩
    simpa only [idx,show (16:ℝ)+1=17 by norm_num] using hHit u _ hu
  have hcard : ((live O (fun j => ∃ u, τ.Hit φ t₀ 16 u (Z j))).card:ℝ) ≤
      ((Finset.univ.filter (fun j => j ∉ O ∧ Z j ∈ S idx)).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have hlen : 0 ≤ τ.len := (div_pos hτ.Bpos hτ.Upos).le.trans hτ.mesh
  have hσlen : 0 ≤ σ.len := hlen.trans hl1
  have hmτ := vp_mean_nonneg τ hlen hτ.Upos.le
  have hmσ := vp_mean_nonneg σ hσlen (hOk idx).Upos.le
  have hmean' := vc_mean_ratio τ σ hlen hτ.Upos hl2 hσlen hb2 (by linarith [hτ.Bpos,hb1]) hu2 (hOk idx).Upos.le
  have hbR : (b idx:ℝ) ≤ 8*logScale N^4*(1+(N:ℝ)*(Cv*σ.mean))+1 :=
    (Nat.ceil_lt_add_one (hx idx).le).le
  calc
    _ ≤ (b idx:ℝ) := (hcard.trans_lt (hcount idx)).le
    _ ≤ _ := hbR
    _ ≤ (9+16384*Cv)*logScale N^4*(1+(N:ℝ)*τ.mean) :=
      vc_arith _ _ _ _ _ hL4 hCv.le hNn hmτ (by linarith) hmσ
    _ ≤ _ := by
      rw [pow_succ]
      have hprod := mul_le_mul_of_nonneg_right hCvN (show 0 ≤ logScale N^4*(1+(N:ℝ)*τ.mean) by positivity)
      nlinarith

end ChaosF.Proofs
