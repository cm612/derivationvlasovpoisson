module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.TubeOmit
public import ChaosF.Section9.LongDefs

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal
open ChaosF S3 VisitTest S9

lemma tube_xT_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → sc xT N ≤ ε := by
  have hneg : 0 < -xT := by norm_num [xT,eta]
  obtain ⟨N₁,hN₁⟩ := sp_absorb (1/ε) (-xT) hneg
  refine ⟨max N₁ 1,fun N hN => ?_⟩
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have h := hN₁ N (show N₁ ≤ N by omega)
  have he : sc xT N = ((N:ℝ)^(-xT))⁻¹ := by
    unfold sc
    rw [Real.rpow_neg hNpos.le,inv_inv]
  rw [he]
  have := inv_anti₀ (show 0 < 1/ε by positivity) h
  rwa [one_div,inv_inv] at this

/-- Section 9 longer-horizon uniform visit counts; the log-four bound with
a data-dependent constant becomes log-five with coefficient one eventually. -/
theorem tube_counts_proof (T pad Cf cf a : ℝ) (ha : 0 < a) (m : ℕ) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∃ mc N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∃ Er : Finset (Fin N), (Er.card : ℝ) ≤ Ca * likelihoodScale N ∧
        ∀ P : Pm, P.m = m → P.mc = mc → 1 ≤ P.C → TubeCounts P φ t₀ Z Er (fun _ => True) 1 := by
  refine ⟨2*a+2,by linarith,5,?_⟩
  by_cases hgood : 0 < T ∧ 0 < pad ∧ 0 < Cf ∧ 0 < cf
  · obtain ⟨hT,hpad,hCf,hcf⟩ := hgood
    obtain ⟨M,hM0,hM⟩ := vp_vel_lint cf hcf
    let Cv := vp_C1 17 Cf M + 1
    have hC1 : 0 ≤ vp_C1 17 Cf M := by
      unfold vp_C1 vp_Cbox
      exact div_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCf.le) sp_C0_nonneg)
          (add_nonneg (mul_nonneg sp_C0_nonneg (pow_nonneg (by norm_num) 3)) hM0)))
        (vp_c_pos 17 Cf (by norm_num) hCf.le).le
    have hCv : 0 < Cv := by dsimp [Cv]; linarith
    let ε := min (pad/16) (min (1/21) (1/(63*max 1 Cf)))
    have hε : 0 < ε := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
    obtain ⟨NH,hNH⟩ := tube_xT_small ε hε
    let d := max ((81*m+163:ℕ):ℝ) (9+16384*Cv)
    let NL := ⌈Real.exp d⌉₊
    refine ⟨max NH NL,?_⟩
    intro f hf φ hφ N hN hN2 t₀ ht
    let H := sc xT N
    have hHε : H ≤ ε := hNH N (by omega)
    have hHpad : H ≤ pad/16 := hHε.trans (min_le_left _ _)
    have hH1 : H ≤ 1/21 := hHε.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hHg : max 1 Cf * (3*H) ≤ 1/21 := by
      have hH' : H ≤ 1/(63*max 1 Cf) :=
        hHε.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hm := (le_div_iff₀ (show 0 < 63*max 1 Cf by positivity)).mp hH'
      nlinarith
    have hHpos : 0 < H := by
      unfold H sc
      exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
    have hd : d ≤ logScale N := by
      have hNL : Real.exp d ≤ (N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show NL ≤ N by omega))
      have hh := Real.log_le_log (Real.exp_pos _) (show Real.exp d ≤ 2*(N:ℝ) by linarith)
      rwa [Real.log_exp] at hh
    have hdm : ((81*m+163:ℕ):ℝ) ≤ logScale N := (le_max_left _ _).trans hd
    have hdC : 9+16384*Cv ≤ logScale N := (le_max_right _ _).trans hd
    haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t₀) :=
      (dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hpad ht)).1
    have hprodEq := (dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hpad ht)).2 N
    have hmass (τ : VisitTest) (hτ : TubeGridOk φ t₀ H τ) :
        RepulsiveChaos.markLaw f t₀ {z | ∃ u, τ.Hit φ t₀ 17 u z} ≤ ENNReal.ofReal (Cv*τ.mean) := by
      apply (vp_one_visit_test T pad Cf cf f hf φ hφ t₀ ht hpad hT H (by linarith) hH1
        17 (by norm_num) M hM0 hM τ (Or.inl hτ.path) hτ.Bpos hτ.Upos hτ.slab.1 hτ.slab.2 hτ.mesh).trans
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (by dsimp [Cv]; linarith)
        (vp_mean_nonneg τ ((div_pos hτ.Bpos hτ.Upos).le.trans hτ.mesh) hτ.Upos.le)
    obtain ⟨G,hG,hvis⟩ := tube_omit hf hφ ht ha hCv hN2 (by linarith : 3*H ≤ 1)
      (by linarith : 3*H < pad) hHg hHpos.le hdm hdC (RepulsiveChaos.markLaw f t₀) hmass
    refine ⟨G,?_,?_⟩
    · rw [hprodEq]
      exact hG
    intro Z hZ
    obtain ⟨Er,hEr,hcount⟩ := hvis Z hZ
    refine ⟨Er,hEr,?_⟩
    intro P hPm hPmc hPC
    intro z hz u l y U hu hul hy hpoly
    rw [hPm] at hz hpoly
    have hb := hpoly y (by simp)
    have hv := hpoly U (by simp)
    rw [vc_rpow_neg] at hb hv
    have hNp : 0 < (N:ℝ)^m := by positivity
    have hbp := (inv_pos.mpr hNp).trans_le hb.1
    have hvp := (inv_pos.mpr hNp).trans_le hv.1
    let τ : VisitTest := ⟨fun v => ref φ t₀ v z,u,l,y,U⟩
    have hτ : TubeGridOk φ t₀ H τ :=
      ⟨⟨z,rfl⟩,⟨hu,hul⟩,hbp,hvp,(div_le_iff₀ hvp).mpr (by linarith)⟩
    have hc := hcount τ z hτ rfl hz hb.1 hb.2 hv.1 hv.2
    have he : tubeCount φ t₀ Z (live Er (fun _ => True)) (Icc u (u+l)) y U z =
        live Er (fun j => ∃ v, τ.Hit φ t₀ 16 v (Z j)) := by
      ext j
      simp [tubeCount,live,VisitTest.Hit,τ]
    rw [he]
    apply hc.trans
    unfold Pm.Lc
    rw [hPmc]
    dsimp [VisitTest.mean,τ]
    rw [show 1 * ((N:ℝ)*l*y^2*(U*min 1 (U^3))) = (N:ℝ)*(l*y^2*U*min 1 (U^3)) by ring]
    have hL := vc_L_ge_one hN2
    have hm := vp_mean_nonneg τ ((div_pos hbp hvp).le.trans hτ.mesh) hvp.le
    dsimp [VisitTest.mean,τ] at hm
    have hh : 0 ≤ logScale N^5*(1+(N:ℝ)*(l*y^2*U*min 1 (U^3))) := by positivity
    calc
      _ = 1*(logScale N^5*(1+(N:ℝ)*(l*y^2*U*min 1 (U^3)))) := by ring
      _ ≤ P.C*(logScale N^5*(1+(N:ℝ)*(l*y^2*U*min 1 (U^3)))) := mul_le_mul_of_nonneg_right hPC hh
      _ = _ := by ring
  · refine ⟨0,?_⟩
    intro f hf
    exact False.elim (hgood ⟨hf.T_pos,hf.pad_pos,hf.C_pos,hf.c_pos⟩)

end ChaosF.Proofs
