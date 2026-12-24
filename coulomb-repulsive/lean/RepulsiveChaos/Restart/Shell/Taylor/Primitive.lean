module
public import RepulsiveChaos.Restart.Shell.Defs
public import RepulsiveChaos.Likelihood.ShellProof
public import RepulsiveChaos.Likelihood.Average

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Continuity in the lag variable of the reference flow at a fixed initial point, on `[0, τ]`. -/
lemma flow_lag_continuousOn {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {t τ : ℝ} (ht : t ∈ paddedWindow T pad)
    (hτ : ∀ u ∈ Icc 0 τ, t + u ∈ paddedWindow T pad) (z : Phase) :
    ContinuousOn (fun u => φ (t+u) t z) (Icc 0 τ) := by
  have hF := hφ.joint_continuous
  have hG : ContinuousOn (fun u : ℝ => ((t+u, t, z) : ℝ × ℝ × Phase)) (Icc 0 τ) :=
    ((continuous_const.add continuous_id).prodMk
      (continuous_const.prodMk continuous_const)).continuousOn
  refine hF.comp hG ?_
  intro u hu
  exact ⟨hτ u hu, ht, mem_univ _⟩

/-- The clamped-free visit integrand with indicator radius `ball * r`, without the `ell` term. -/
noncomputable def visitHb (φ : ℝ → ℝ → Phase → Phase) (t ball r : ℝ) (z z' : Phase) (u : ℝ) : ℝ :=
  if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ ball * r then
    min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0

/-- The visit integrand of `shellVisit` with `ell` in place of `shellEll`. -/
noncomputable def visitGl (φ : ℝ → ℝ → Phase → Phase) (t ball r ell : ℝ) (z z' : Phase) (u : ℝ) : ℝ :=
  if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ ball * r then
    ell + min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0

lemma visitHb_nonneg (φ : ℝ → ℝ → Phase → Phase) (t ball r : ℝ) (z z' : Phase) (u : ℝ)
    (hr : 0 < r) : 0 ≤ visitHb φ t ball r z z' u := by
  unfold visitHb
  split_ifs
  · exact le_min zero_le_one (by linarith [norm_nonneg ((φ (t+u) t z).2 - (φ (t+u) t z').2)])
  · exact le_rfl

lemma visitHb_integrableOn {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {t L : ℝ} (ht : t ∈ paddedWindow T pad)
    (hτ : ∀ u ∈ Icc 0 L, t + u ∈ paddedWindow T pad) (z z' : Phase) (ball r : ℝ) (hr : 0 ≤ r) :
    IntegrableOn (fun u => visitHb φ t ball r z z' u) (Icc 0 L) := by
  have hcz := flow_lag_continuousOn hφ ht hτ z
  have hcz' := flow_lag_continuousOn hφ ht hτ z'
  have hX : ContinuousOn (fun u => (φ (t+u) t z).1 - (φ (t+u) t z').1) (Icc 0 L) :=
    (continuous_fst.comp_continuousOn hcz).sub (continuous_fst.comp_continuousOn hcz')
  have hV : ContinuousOn (fun u => (φ (t+u) t z).2 - (φ (t+u) t z').2) (Icc 0 L) :=
    (continuous_snd.comp_continuousOn hcz).sub (continuous_snd.comp_continuousOn hcz')
  exact shell_visit_integrable (ρ := ball * r) hr hX hV

/-- Lag-interval bounds for the visit weight `I = L r² + r⁻¹ ∫_{[S,L]} visitGl` (with `ell = r/L`). -/
lemma visit_lag_bounds {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {t ball r L S Cvis : ℝ} (ht : t ∈ paddedWindow T pad)
    (hτ : ∀ u ∈ Icc 0 L, t + u ∈ paddedWindow T pad) (z z' : Phase)
    (hball : 0 < ball) (hr : 0 < r) (hrL : r ≤ L) (hL1 : L ≤ 1) (hr1 : r ≤ 1)
    (hS0 : 0 ≤ S) (hSL : S ≤ L)
    (hCV : ∫ u in Icc 0 L, visitHb φ t ball r z z' u ≤ Cvis * r) :
    0 ≤ L * r ^ 2 + r⁻¹ * ∫ u in Icc S L, visitGl φ t ball r (r / L) z z' u ∧
    L * r ^ 2 + r⁻¹ * ∫ u in Icc S L, visitGl φ t ball r (r / L) z z' u ≤ 2 + Cvis ∧
    L * r ^ 2 ≤ L * r ^ 2 + r⁻¹ * ∫ u in Icc S L, visitGl φ t ball r (r / L) z z' u ∧
    ∫ u in Icc S L, visitHb φ t ball r z z' u ≤
      r * (L * r ^ 2 + r⁻¹ * ∫ u in Icc S L, visitGl φ t ball r (r / L) z z' u) := by
  have hLpos : 0 < L := lt_of_lt_of_le hr hrL
  have hLr : 0 ≤ L * r ^ 2 := mul_nonneg hLpos.le (sq_nonneg r)
  have hHb : IntegrableOn (fun u => visitHb φ t ball r z z' u) (Icc 0 L) :=
    visitHb_integrableOn hφ ht hτ z z' ball r hr.le
  have hInd : IntegrableOn (fun u => if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ ball * r
      then (1:ℝ) else 0) (Icc 0 L) := by
    have hX : ContinuousOn (fun u => (φ (t+u) t z).1 - (φ (t+u) t z').1) (Icc 0 L) :=
      (continuous_fst.comp_continuousOn (flow_lag_continuousOn hφ ht hτ z)).sub
        (continuous_fst.comp_continuousOn (flow_lag_continuousOn hφ ht hτ z'))
    refine (shell_visit_integrable (ρ := ball * r) (r := 1) zero_le_one hX
      (continuousOn_const (c := (0:Pos)))).congr_fun (fun u _ => ?_) measurableSet_Icc
    by_cases hu : ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ ball * r <;> simp [hu]
  have hG : IntegrableOn (fun u => visitGl φ t ball r (r / L) z z' u) (Icc 0 L) := by
    have hsum : IntegrableOn (fun u => r / L * (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ ball * r
        then (1:ℝ) else 0) + visitHb φ t ball r z z' u) (Icc 0 L) :=
      (hInd.const_mul (r / L)).add hHb
    refine hsum.congr_fun (fun u _ => ?_) measurableSet_Icc
    by_cases hu : ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ ball * r <;> simp [visitGl, visitHb, hu]
  have hGnn : ∀ u, 0 ≤ visitGl φ t ball r (r / L) z z' u := by
    intro u
    unfold visitGl
    split_ifs
    · exact add_nonneg (div_nonneg hr.le hLpos.le)
        (le_min zero_le_one (by linarith [norm_nonneg ((φ (t+u) t z).2 - (φ (t+u) t z').2)]))
    · exact le_rfl
  have hHnn : ∀ u, 0 ≤ visitHb φ t ball r z z' u := fun u => visitHb_nonneg φ t ball r z z' u hr
  have hIG_nn : 0 ≤ ∫ u in Icc S L, visitGl φ t ball r (r / L) z z' u :=
    setIntegral_nonneg measurableSet_Icc (fun u _ => hGnn u)
  have hGS : IntegrableOn (fun u => visitGl φ t ball r (r / L) z z' u) (Icc S L) :=
    hG.mono_set (Icc_subset_Icc hS0 le_rfl)
  have hHS : IntegrableOn (fun u => visitHb φ t ball r z z' u) (Icc S L) :=
    hHb.mono_set (Icc_subset_Icc hS0 le_rfl)
  have hconst : IntegrableOn (fun _ : ℝ => r / L) (Icc S L) := integrableOn_const
  have hvol : volume.real (Icc S L) = L - S := by
    rw [Real.volume_real_Icc, max_eq_left (by linarith)]
  -- upper bound on the Gl integral
  have hIG_le : ∫ u in Icc S L, visitGl φ t ball r (r / L) z z' u ≤ (r / L) * (L - S) + Cvis * r := by
    have h1 : ∫ u in Icc S L, visitGl φ t ball r (r / L) z z' u ≤
        ∫ u in Icc S L, (r / L + visitHb φ t ball r z z' u) := by
      refine setIntegral_mono_on hGS (hconst.add hHS) measurableSet_Icc (fun u _ => ?_)
      unfold visitGl visitHb
      split_ifs <;> linarith [div_nonneg hr.le hLpos.le]
    have h2 : ∫ u in Icc S L, (r / L + visitHb φ t ball r z z' u) =
        (r / L) * (L - S) + ∫ u in Icc S L, visitHb φ t ball r z z' u := by
      rw [integral_add hconst hHS, setIntegral_const, hvol, smul_eq_mul]; ring
    have h3 : ∫ u in Icc S L, visitHb φ t ball r z z' u ≤ Cvis * r := by
      refine le_trans ?_ hCV
      exact setIntegral_mono_set hHb (ae_of_all _ fun u => hHnn u)
        (ae_of_all _ fun x => fun hx => Icc_subset_Icc hS0 le_rfl hx)
    linarith
  -- the lower bound by the Hb integral
  have hJ_le : ∫ u in Icc S L, visitHb φ t ball r z z' u ≤
      ∫ u in Icc S L, visitGl φ t ball r (r / L) z z' u := by
    refine setIntegral_mono_on hHS hGS measurableSet_Icc (fun u _ => ?_)
    unfold visitGl visitHb
    split_ifs <;> linarith [div_nonneg hr.le hLpos.le]
  have hLr1 : L * r ^ 2 ≤ 1 := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    calc L * r ^ 2 ≤ 1 * r ^ 2 := mul_le_mul_of_nonneg_right hL1 (sq_nonneg r)
      _ ≤ 1 := by linarith
  have e1 : r⁻¹ * ((r / L) * (L - S)) = (L - S) / L := by field_simp
  have e2 : r⁻¹ * (Cvis * r) = Cvis := by field_simp
  have hrIG : r⁻¹ * ∫ u in Icc S L, visitGl φ t ball r (r / L) z z' u ≤ 1 + Cvis := by
    calc r⁻¹ * ∫ u in Icc S L, visitGl φ t ball r (r / L) z z' u
        ≤ r⁻¹ * ((r / L) * (L - S) + Cvis * r) :=
          mul_le_mul_of_nonneg_left hIG_le (inv_nonneg.2 hr.le)
      _ = r⁻¹ * ((r / L) * (L - S)) + r⁻¹ * (Cvis * r) := by ring
      _ = (L - S) / L + Cvis := by rw [e1, e2]
      _ ≤ 1 + Cvis := by
          have : (L - S) / L ≤ 1 := (div_le_one hLpos).2 (by linarith)
          linarith
  have hr_mul : r * (r⁻¹ * ∫ u in Icc S L, visitGl φ t ball r (r / L) z z' u)
      = ∫ u in Icc S L, visitGl φ t ball r (r / L) z z' u := mul_inv_cancel_left₀ hr.ne' _
  refine ⟨add_nonneg hLr (mul_nonneg (inv_nonneg.2 hr.le) hIG_nn), ?_, ?_, ?_⟩
  · linarith
  · exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 hr.le) hIG_nn)
  · calc ∫ u in Icc S L, visitHb φ t ball r z z' u
        ≤ ∫ u in Icc S L, visitGl φ t ball r (r / L) z z' u := hJ_le
      _ = r * (r⁻¹ * ∫ u in Icc S L, visitGl φ t ball r (r / L) z z' u) := hr_mul.symm
      _ ≤ r * (L * r ^ 2 + r⁻¹ * ∫ u in Icc S L, visitGl φ t ball r (r / L) z z' u) :=
          mul_le_mul_of_nonneg_left (by linarith) hr.le

/-- Norm of a lag integral from a pointwise bound by `A h + D` on `[S, L]`. -/
lemma norm_integral_lag_le {g h : ℝ → ℝ} {S L A D : ℝ} (hSL : S ≤ L)
    (hh : IntegrableOn h (Icc S L)) (hg : ∀ u ∈ Icc S L, ‖g u‖ ≤ A * h u + D) :
    ‖∫ u in Icc S L, g u‖ ≤ A * (∫ u in Icc S L, h u) + D * (L - S) := by
  have hconst : IntegrableOn (fun _ : ℝ => D) (Icc S L) := integrableOn_const
  have hvol : volume.real (Icc S L) = L - S := by
    rw [Real.volume_real_Icc, max_eq_left (by linarith)]
  calc ‖∫ u in Icc S L, g u‖ ≤ ∫ u in Icc S L, ‖g u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Icc S L, (A * h u + D) :=
        integral_mono_of_nonneg (ae_of_all _ fun u => norm_nonneg _)
          ((hh.const_mul A).add hconst)
          ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun u hu => hg u hu))
    _ = A * (∫ u in Icc S L, h u) + D * (L - S) := by
        rw [integral_add (hh.const_mul A) hconst, integral_const_mul, setIntegral_const, hvol,
          smul_eq_mul]; ring

/-- (ST2) `0 ≤ I ≤ B` and `|P| ≤ B U I` (conjunct 1 of `shell_taylor`).  `I ≤ lagEnd r² + r⁻¹ (ell + 1) ∫ 1[…] ≤ 1 + 2 Cvis` from `characteristic_visit`
(`min 1 (r+|Δv|) ≥ r` so time-in-ball `≤ Cvis`; `ell ≤ 1` since `r ≤ R ≤ lagEnd`); `|P|`: `shell_centred_pt` with `Cball = 4`, `CK = Csh r²/max²`
(kernel sup is `Csh/max²`), pair term `≤ U r⁻¹ ∫ 1[…] min(1, r+|Δv|) ≤ U I`; the three row terms are each `≤ shellD = O(Csh r³/max²)`,
times `lagEnd` gives `U · lagEnd r² = U · m/N ≤ U I`. -/
theorem shell_visit_and_primitive_bound (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 4 ≤ ball) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z z' : Phase,
        0 ≤ shellVisit δ N late sh.r ball φ t z z' ∧ shellVisit δ N late sh.r ball φ t z z' ≤ B ∧
        |shellPrimitive δ N late sh f φ t z z'| ≤
          B*shellU δ N sh.r*shellVisit δ N late sh.r ball φ t z z' := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨1, one_pos, 0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨Cvis, τ₀, hCvis, hτ₀, hCV⟩ := characteristic_visit T pad Cdata cdata ball (by linarith)
  obtain ⟨N₀, hN₀⟩ := outer_avgTau_eventually δ hδ' (min τ₀ (pad/2)) (lt_min hτ₀ (by linarith))
  obtain ⟨vol, hvol⟩ : ∃ v : ℝ, v = volume.real (Metric.ball (0:Pos) 1) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ e : ℝ, e = ∫ y : Pos, Real.exp (-cdata * ‖y‖) := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ k : ℝ, k = (10 * Cdata + 1920 * Cdata ^ 2 * vol * E) * Csh := ⟨_, rfl⟩
  refine ⟨2 + Cvis + |K0|, by linarith [abs_nonneg K0], N₀, ?_⟩
  intro N f φ t late sh hN hS z z'
  have hf := hS.data
  have hflow := hS.flow
  have hVal := hS.valid
  have hr0 : 0 < sh.r := hVal.1
  have hrR : sh.r ≤ radiusR δ N := hVal.2.1
  have hC : 0 < Cdata := hf.C_pos
  have hT0 : 0 < T := hf.T_pos
  have ht0 : 0 ≤ t := hS.time.1
  have htT : t ≤ T := hS.time.2
  have h2 := hS.two_le
  have hNpos : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hτN : avgTau δ N ≤ min τ₀ (pad/2) := hN₀ N hN
  have hτ1 : avgTau δ N ≤ τ₀ := le_trans hτN (min_le_left _ _)
  have hτ2 : avgTau δ N ≤ pad/2 := le_trans hτN (min_le_right _ _)
  have hτpos : 0 < avgTau δ N := by unfold avgTau; positivity
  have hτ1' : avgTau δ N ≤ 1 := by
    unfold avgTau; exact Real.rpow_le_one_of_one_le_of_nonpos hNpos (by linarith)
  have hRτ : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau; exact Real.rpow_le_rpow_of_exponent_le hNpos (by linarith)
  have hR1 : radiusR δ N ≤ 1 := by
    unfold radiusR; exact Real.rpow_le_one_of_one_le_of_nonpos hNpos (by linarith)
  have hS0 : 0 ≤ lagStart δ N late := by unfold lagStart; split_ifs <;> linarith
  have hSL : lagStart δ N late ≤ lagEnd δ N late := by
    unfold lagStart lagEnd; split_ifs <;> linarith
  have hLA : lagEnd δ N late ≤ avgTau δ N := by unfold lagEnd; split_ifs <;> linarith
  have hLp : lagEnd δ N late ≤ pad / 2 := le_trans hLA hτ2
  have hL1 : lagEnd δ N late ≤ 1 := le_trans hLA hτ1'
  have hrL : sh.r ≤ lagEnd δ N late := by unfold lagEnd; split_ifs <;> linarith
  have hr1 : sh.r ≤ 1 := le_trans hrR hR1
  have hLpos : 0 < lagEnd δ N late := lt_of_lt_of_le hr0 hrL
  have ht : t ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hτ : ∀ u ∈ Icc 0 (lagEnd δ N late), t + u ∈ paddedWindow T pad :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hwin : averagingWindow T pad (lagEnd δ N late) t :=
    ⟨⟨ht0, htT⟩, fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩, hLpos⟩
  have hCV' : ∫ u in Icc 0 (lagEnd δ N late), visitHb φ t ball sh.r z z' u ≤ Cvis * sh.r :=
    hCV f hf φ hflow t (lagEnd δ N late) sh.r hwin (le_trans hLA hτ1) hr0 hrL z z'
  -- the visit weight in the shape of the lag bound lemma
  have hc0 : shellMass δ N late sh.r / N = lagEnd δ N late * sh.r ^ 2 := by
    unfold shellMass
    have hN0 : (N:ℝ) ≠ 0 := ne_of_gt (by linarith)
    field_simp
  have hVEq : shellVisit δ N late sh.r ball φ t z z' =
      lagEnd δ N late * sh.r ^ 2 + sh.r⁻¹ * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        visitGl φ t ball sh.r (sh.r / lagEnd δ N late) z z' u := by
    rw [← hc0]
    rfl
  obtain ⟨hI0, hI1, hLrI, hJI⟩ := visit_lag_bounds hflow.1 ht hτ z z' (by linarith) hr0 hrL hL1 hr1
    hS0 hSL hCV'
  rw [hVEq]
  set IV := lagEnd δ N late * sh.r ^ 2 + sh.r⁻¹ * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
    visitGl φ t ball sh.r (sh.r / lagEnd δ N late) z z' u with hIV
  refine ⟨hI0, ?_, ?_⟩
  · linarith [abs_nonneg K0]
  -- kernel and centred-score bounds
  have hKodd := hVal.2.2.2.2.1
  have hKs := hVal.2.2.2.2.2.1
  have hKsup := hVal.2.2.2.2.2.2.1
  have hM0 : 0 < max sh.r (coreRadius δ N) := lt_max_of_lt_left hr0
  obtain ⟨CK, hCK⟩ : ∃ c : ℝ, c = Csh * sh.r ^ 2 / (max sh.r (coreRadius δ N)) ^ 2 := ⟨_, rfl⟩
  have hCK0 : 0 ≤ CK := by
    rw [hCK]; exact div_nonneg (mul_nonneg hCsh.le (sq_nonneg _)) (sq_nonneg _)
  have hCKr : CK / sh.r ^ 2 = Csh / (max sh.r (coreRadius δ N)) ^ 2 := by
    rw [hCK]; field_simp
  have hKb : ∀ x : Pos, ‖sh.kernel x‖ ≤ CK / sh.r ^ 2 := fun x => by
    rw [hCKr]; exact hKsup x
  have hvol0 : 0 ≤ vol := by rw [hvol]; exact measureReal_nonneg
  have hE0 : 0 ≤ E := by
    rw [hE]; exact integral_nonneg fun y => (Real.exp_pos _).le
  have hDeq : shellD Cdata cdata 4 CK sh.r =
      640 * Cdata ^ 2 * vol * E * Csh * sh.r ^ 3 / (max sh.r (coreRadius δ N)) ^ 2 := by
    unfold shellD
    rw [← hvol, ← hE, hCKr]
    ring
  have hD0 : 0 ≤ shellD Cdata cdata 4 CK sh.r := by
    rw [hDeq]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (sq_nonneg Cdata)) hvol0) hE0) hCsh.le) (pow_nonneg hr0.le 3)) (sq_nonneg _)
  have hA0 : 0 ≤ 2 * Cdata * (1 + 4) * (CK / sh.r ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) (by norm_num))
      (div_nonneg hCK0 (sq_nonneg _))
  have hch : 0 ≤ charge N := by unfold charge; exact inv_nonneg.2 (Nat.cast_nonneg N)
  have hU0 : 0 ≤ shellU δ N sh.r := by
    unfold shellU charge
    exact div_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) hr0.le) (sq_nonneg _)
  have hK3 : 0 ≤ 1920 * Cdata ^ 2 * vol * E * Csh :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hvol0) hE0) hCsh.le
  have hAr : charge N * (2 * Cdata * (1 + 4) * (CK / sh.r ^ 2) * sh.r)
      = 10 * Cdata * Csh * shellU δ N sh.r := by
    rw [hCKr]; unfold shellU charge; ring
  have hDL : charge N * (3 * shellD Cdata cdata 4 CK sh.r * lagEnd δ N late)
      = 1920 * Cdata ^ 2 * vol * E * Csh * shellU δ N sh.r * (lagEnd δ N late * sh.r ^ 2) := by
    rw [hDeq]; unfold shellU charge; ring
  have hprim_int : IntegrableOn (fun u => visitHb φ t 4 sh.r z z' u)
      (Icc (lagStart δ N late) (lagEnd δ N late)) :=
    (visitHb_integrableOn hflow.1 ht hτ z z' 4 sh.r hr0.le).mono_set (Icc_subset_Icc hS0 le_rfl)
  have hHS' : IntegrableOn (fun u => visitHb φ t ball sh.r z z' u)
      (Icc (lagStart δ N late) (lagEnd δ N late)) :=
    (visitHb_integrableOn hflow.1 ht hτ z z' ball sh.r hr0.le).mono_set (Icc_subset_Icc hS0 le_rfl)
  have hcentred : ∀ u ∈ Icc (lagStart δ N late) (lagEnd δ N late),
      ‖(1 - u / avgTau δ N) * centredScore f sh.kernel (t + u) (φ (t + u) t z) (φ (t + u) t z')‖
        ≤ 2 * Cdata * (1 + 4) * (CK / sh.r ^ 2) * visitHb φ t 4 sh.r z z' u
          + 3 * shellD Cdata cdata 4 CK sh.r := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans hS0 hu.1
    have hu1 : u ≤ avgTau δ N := le_trans hu.2 hLA
    have hw : |1 - u / avgTau δ N| ≤ 1 := by
      rw [abs_le]; constructor
      · have : u / avgTau δ N ≤ 1 := (div_le_one hτpos).2 hu1
        linarith
      · have : 0 ≤ u / avgTau δ N := div_nonneg hu0 hτpos.le
        linarith
    have hs : t + u ∈ paddedWindow T pad := ⟨by linarith, by linarith [hu.2]⟩
    have hc := shell_centred_pt hf (by norm_num : (0:ℝ) ≤ 4) hr0 hCK0 hKodd hKb hKs hs
      (φ (t + u) t z) (φ (t + u) t z')
    calc ‖(1 - u / avgTau δ N) * centredScore f sh.kernel (t + u) (φ (t + u) t z) (φ (t + u) t z')‖
        = |1 - u / avgTau δ N| * ‖centredScore f sh.kernel (t + u) (φ (t + u) t z) (φ (t + u) t z')‖ := by
          rw [norm_mul, Real.norm_eq_abs]
      _ ≤ 1 * ‖centredScore f sh.kernel (t + u) (φ (t + u) t z) (φ (t + u) t z')‖ :=
          mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hc
  have hPint := norm_integral_lag_le (g := fun u => (1 - u / avgTau δ N) *
      centredScore f sh.kernel (t + u) (φ (t + u) t z) (φ (t + u) t z'))
    (h := fun u => visitHb φ t 4 sh.r z z' u) (A := 2 * Cdata * (1 + 4) * (CK / sh.r ^ 2))
    (D := 3 * shellD Cdata cdata 4 CK sh.r) hSL hprim_int hcentred
  have hle4 : 4 * sh.r ≤ ball * sh.r := mul_le_mul_of_nonneg_right hball hr0.le
  have hH4J : ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), visitHb φ t 4 sh.r z z' u ≤
      ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), visitHb φ t ball sh.r z z' u := by
    refine setIntegral_mono_on hprim_int hHS' measurableSet_Icc (fun u _ => ?_)
    unfold visitHb
    split_ifs with h1 h2 <;>
      first
      | exact le_refl _
      | exact absurd (h1.trans hle4) h2
      | exact le_min zero_le_one (by linarith [norm_nonneg ((φ (t + u) t z).2 - (φ (t + u) t z').2)])
  have hPeq : shellPrimitive δ N late sh f φ t z z' = charge N * ∫ u in
      Icc (lagStart δ N late) (lagEnd δ N late),
        (1 - u / avgTau δ N) * centredScore f sh.kernel (t + u) (φ (t + u) t z) (φ (t + u) t z') :=
    rfl
  rw [hPeq, abs_mul, abs_of_nonneg hch]
  calc charge N * |∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        (1 - u / avgTau δ N) * centredScore f sh.kernel (t + u) (φ (t + u) t z) (φ (t + u) t z')|
      ≤ charge N * (2 * Cdata * (1 + 4) * (CK / sh.r ^ 2) *
          (∫ u in Icc (lagStart δ N late) (lagEnd δ N late), visitHb φ t 4 sh.r z z' u)
          + 3 * shellD Cdata cdata 4 CK sh.r * (lagEnd δ N late - lagStart δ N late)) :=
        mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact hPint) hch
    _ ≤ charge N * (2 * Cdata * (1 + 4) * (CK / sh.r ^ 2) * (sh.r * IV)
          + 3 * shellD Cdata cdata 4 CK sh.r * lagEnd δ N late) := by
        apply mul_le_mul_of_nonneg_left _ hch
        have hA1 : 2 * Cdata * (1 + 4) * (CK / sh.r ^ 2) *
            (∫ u in Icc (lagStart δ N late) (lagEnd δ N late), visitHb φ t 4 sh.r z z' u)
            ≤ 2 * Cdata * (1 + 4) * (CK / sh.r ^ 2) * (sh.r * IV) :=
          mul_le_mul_of_nonneg_left (le_trans hH4J hJI) hA0
        have hD1 : 3 * shellD Cdata cdata 4 CK sh.r * (lagEnd δ N late - lagStart δ N late)
            ≤ 3 * shellD Cdata cdata 4 CK sh.r * lagEnd δ N late :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) hD0)
        linarith
    _ = (charge N * (2 * Cdata * (1 + 4) * (CK / sh.r ^ 2) * sh.r)) * IV
          + charge N * (3 * shellD Cdata cdata 4 CK sh.r * lagEnd δ N late) := by ring
    _ = 10 * Cdata * Csh * shellU δ N sh.r * IV
          + 1920 * Cdata ^ 2 * vol * E * Csh * shellU δ N sh.r * (lagEnd δ N late * sh.r ^ 2) := by
        rw [hAr, hDL]
    _ ≤ 10 * Cdata * Csh * shellU δ N sh.r * IV
          + 1920 * Cdata ^ 2 * vol * E * Csh * shellU δ N sh.r * IV := by
        have h1 : 1920 * Cdata ^ 2 * vol * E * Csh * shellU δ N sh.r * (lagEnd δ N late * sh.r ^ 2)
            ≤ 1920 * Cdata ^ 2 * vol * E * Csh * shellU δ N sh.r * IV :=
          mul_le_mul_of_nonneg_left hLrI (mul_nonneg hK3 hU0)
        linarith
    _ = K0 * shellU δ N sh.r * IV := by rw [hK0]; ring
    _ ≤ |K0| * shellU δ N sh.r * IV :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K0) hU0) hI0
    _ ≤ (2 + Cvis + |K0|) * shellU δ N sh.r * IV :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hU0) hI0

end RepulsiveChaos
