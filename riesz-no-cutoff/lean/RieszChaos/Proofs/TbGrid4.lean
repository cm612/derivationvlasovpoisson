module

public import RieszChaos.Proofs.TbGrid3

/-!
# Scale sum for the Frobenius lower bound (brief File 4, `tb_frob`)

For one scale `r` the counted lattice pairs `tbScaleSet` carry entry-squared mass
`≥ c t`; the counted sets at scales `r' > 8 r` are disjoint; summing over the
dyadic-type scales `r_j = 16^j r₀` gives `≥ c t J` with `J ≈ log m / log 16`.

The measurability input is the explicit hypothesis `hJm` (see `tb_entry_lower`).
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal
open scoped Classical

namespace RieszChaos

variable {T : ℝ} {f : ℝ → Phase → ℝ} {D : LinearisedPropagatorData 2 T f}

/-- The counted lattice pairs at one scale. -/
noncomputable def tbScaleSet (R₀ : ℝ) (P : TbData D) (m : ℕ) (t r : ℝ) :
    Finset (Phase × Phase) :=
  tbCountSet (tbCentres R₀ m)
    (⋃ k ∈ Finset.range ⌊t / (16 * r)⌋₊, tbS P (t / 4 + 8 * r * k) r) m

/-- The times `σ_k = t/4 + 8 r k` for `k < ⌊t/(16 r)⌋₊` lie in `[t/4, 3t/4]`. -/
lemma tb_sigma_mem {t r : ℝ} (ht : 0 < t) (hr : 0 < r) {k : ℕ}
    (hk : k < ⌊t / (16 * r)⌋₊) : t / 4 + 8 * r * k ∈ Icc (t / 4) (3 * t / 4) := by
  have hx : 0 ≤ t / (16 * r) := by positivity
  have hk' : (k : ℝ) + 1 ≤ ((⌊t / (16 * r)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hk
  have hfl := Nat.floor_le hx
  have e : r * (t / (16 * r)) = t / 16 := by field_simp
  have hrk : r * ((k : ℝ) + 1) ≤ t / 16 := by
    have := mul_le_mul_of_nonneg_left (le_trans hk' hfl) hr.le
    linarith
  have hk0 : 0 ≤ r * (k : ℝ) := mul_nonneg hr.le (Nat.cast_nonneg k)
  constructor
  · nlinarith
  · nlinarith

/-- Witnesses of a counted pair. -/
lemma tb_scale_witness (R₀ : ℝ) (P : TbData D) {m : ℕ} {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    {ab : Phase × Phase} (hab : ab ∈ tbScaleSet R₀ P m t r) :
    ∃ σ ∈ Icc (t / 4) (3 * t / 4), ∃ p ∈ tbS P σ r,
      dist p.1 ab.1 ≤ 1 / (m : ℝ) ∧ dist p.2 ab.2 ≤ 1 / (m : ℝ) := by
  unfold tbScaleSet tbCountSet at hab
  obtain ⟨-, hex⟩ := Finset.mem_filter.mp hab
  obtain ⟨p, hp, h1, h2⟩ := hex
  obtain ⟨k, hk, hpk⟩ := Set.mem_iUnion₂.mp hp
  exact ⟨_, tb_sigma_mem ht hr (Finset.mem_range.mp hk), p, hpk, h1, h2⟩

/-- Counted pairs at scales `r < r'` with `8 r < r'` are different: the pair is
`tbGood` at both scales, which forces `r' ≤ 8 r`. -/
lemma tb_scale_disjoint (R₀ : ℝ) (P : TbData D) {m : ℕ} (hm : 1 ≤ m) {t r r' : ℝ}
    (ht : t ∈ Ioc 0 P.t₁) (hr : r ∈ Ioc 0 (P.c₁ * t)) (hr' : r' ∈ Ioc 0 (P.c₁ * t))
    (hcr : 2 / (m : ℝ) ≤ P.c₂ * r) (hcr' : 2 / (m : ℝ) ≤ P.c₂ * r') (hrr : 8 * r < r') :
    Disjoint (tbScaleSet R₀ P m t r) (tbScaleSet R₀ P m t r') := by
  rw [Finset.disjoint_left]
  intro ab h1 h2
  obtain ⟨σ, hσ, p, hp, hpa, hpb⟩ := tb_scale_witness R₀ P ht.1 hr.1 h1
  obtain ⟨σ', hσ', p', hp', hpa', hpb'⟩ := tb_scale_witness R₀ P ht.1 hr'.1 h2
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hle : 1 / (m : ℝ) ≤ 2 / (m : ℝ) := by gcongr; norm_num
  have hz1 : ‖ab.1 - p.1‖ ≤ P.c₂ * r := by
    rw [← dist_eq_norm, dist_comm]; linarith
  have hz2 : ‖ab.2 - p.2‖ ≤ P.c₂ * r := by
    rw [← dist_eq_norm, dist_comm]; linarith
  have hw1 : ‖ab.1 - p'.1‖ ≤ P.c₂ * r' := by
    rw [← dist_eq_norm, dist_comm]; linarith
  have hw2 : ‖ab.2 - p'.2‖ ≤ P.c₂ * r' := by
    rw [← dist_eq_norm, dist_comm]; linarith
  have hσI : σ ∈ Icc (0 : ℝ) t := ⟨by linarith [hσ.1, ht.1.le], by linarith [hσ.2, ht.1]⟩
  obtain ⟨-, -, hYs, hYσ⟩ := P.stable t ht σ hσ r hr p.1 p.2 ab.1 ab.2 hp hz1 hz2
  obtain ⟨-, -, hYs', -⟩ := P.stable t ht σ' hσ' r' hr' p'.1 p'.2 ab.1 ab.2 hp' hw1 hw2
  have h3 := hYs' σ hσI
  have h4 : |σ - σ'| ≥ 0 := abs_nonneg _
  have : r' + |σ - σ'| ≤ 8 * r := by linarith
  linarith

/-- The Frobenius contribution of one scale: `c t ≤ ∑_{counted} entry²`. -/
lemma tb_scale_sum (h : PathLossProfile T f) (P : TbData D) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hsub : ∀ σ ∈ Icc (0 : ℝ) P.t₁, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      ∀ p ∈ tbS P σ r, p.1 ∈ closedBall (0 : Phase) R₀ ∧ p.2 ∈ closedBall (0 : Phase) R₀)
    (hJm : ∀ t ∈ Ioc 0 P.t₁, AEStronglyMeasurable
      (fun p : Phase × Phase => J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ioc 0 P.t₁ , ∀ r : ℝ, 0 < r →
      r ≤ P.c₁ * t → r ≤ t / 64 → 2 / (m : ℝ) ≤ P.c₂ * r →
      c * t ≤ ∑ ab ∈ tbScaleSet R₀ P m t r, (tbEntry D m t ab.1 ab.2) ^ 2 := by
  haveI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  obtain ⟨cv, hcv, hvol⟩ := tb_vol_union h P
  obtain ⟨F, hF0, hFb⟩ := tb_density_upper h (2 * R₀ + 5) (by linarith)
  obtain ⟨μlow, hμpos, hμ⟩ := tb_density_lower h P.ht₁ P.ht₁T (R := 2 * R₀ + 5) (by linarith)
  have hlow : ∀ q ∈ closedBall (0 : Phase) (2 * R₀ + 5), μlow ≤ f 0 q :=
    fun q hq => hμ 0 ⟨le_rfl, P.ht₁.le⟩ q hq
  set F1 : ℝ := F + 1 with hF1
  have hF1pos : 0 < F1 := by linarith
  set K : ℝ := F1 ^ 2 * tbW ^ 4 with hK
  have hKpos : 0 < K := mul_pos (by positivity) (pow_pos tbW_pos 4)
  set cM : ℝ := μlow * tbW ^ 2 / 4 ^ 6 with hcM
  have hcMpos : 0 < cM := by rw [hcM]; have := tbW_pos; positivity
  refine ⟨cv * P.c₀ ^ 2 * cM ^ 4 / K, by have := P.hc₀; positivity, ?_⟩
  intro m hm t ht r hr hrt hr64 hcr
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ht0 := ht.1
  have htt : t ≤ P.t₁ := ht.2
  have hr1 : r ≤ 1 := by
    have := P.hc₁1; have := P.ht₁1; nlinarith [ht.2]
  set S := tbScaleSet R₀ P m t r with hS
  set Z : ℝ := (1 / (m : ℝ)) ^ 12 with hZ
  have hZpos : 0 < Z := by rw [hZ]; positivity
  set W : ℝ := P.c₀ ^ 2 * cM ^ 4 * Z / r ^ 2 with hW
  have hWnn : 0 ≤ W := div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hcMpos.le 4)) hZpos.le) (sq_nonneg _)
  set Q : ℝ := P.c₀ / r * (cM * (1 / (m : ℝ)) ^ 3 * (cM * (1 / (m : ℝ)) ^ 3)) with hQ
  have hQsq : Q ^ 2 = W := by rw [hQ, hW, hZ]; ring
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ cM * (1 / (m : ℝ)) ^ 3 := by positivity
    rw [hQ]; exact mul_nonneg (div_nonneg P.hc₀.le hr.le) (mul_nonneg this this)
  -- counting
  have hC : ∀ a ∈ tbCentres R₀ m, a ∈ closedBall (0 : Phase) (2 * R₀ + 4) :=
    fun a ha => tb_centres_mem_ball hR₀ hm ha
  have hcov : ∀ p : Phase, ‖p‖ ≤ R₀ → ∃ c ∈ tbCentres R₀ m, dist p c ≤ 1 / m :=
    fun p hp => tb_cover hR₀ (by omega) p (le_trans (norm_fst_le p) hp) (le_trans (norm_snd_le p) hp)
  have hUm : MeasurableSet (⋃ k ∈ Finset.range ⌊t / (16 * r)⌋₊, tbS P (t / 4 + 8 * r * k) r) :=
    Finset.measurableSet_biUnion _ fun k hk => by
      have hσ := tb_sigma_mem ht0 hr (Finset.mem_range.mp hk)
      exact tbS_measurable P ⟨by linarith [hσ.1], by linarith [hσ.2, P.ht₁T]⟩ r
  have hU : ∀ p ∈ (⋃ k ∈ Finset.range ⌊t / (16 * r)⌋₊, tbS P (t / 4 + 8 * r * k) r),
      ‖p.1‖ ≤ R₀ ∧ ‖p.2‖ ≤ R₀ := by
    intro p hp
    obtain ⟨k, hk, hpk⟩ := Set.mem_iUnion₂.mp hp
    have hσ := tb_sigma_mem ht0 hr (Finset.mem_range.mp hk)
    obtain ⟨h1, h2⟩ := hsub _ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ r hr.le hr1 p hpk
    exact ⟨by simpa using h1, by simpa using h2⟩
  have hcount := tb_count h hm hR₀ hC hcov hUm hU hF1pos.le
    (fun q hq => (hFb q hq).trans (by linarith)) (u := cv * (t * r ^ 2))
    (hvol t ht r hr hrt hr64)
  have hcount' : cv * (t * r ^ 2) ≤ (S.card : ℝ) * K * Z := hcount
  -- entry lower bound on the counted pairs
  have hentry : ∀ ab ∈ S, Q ^ 2 ≤ (tbEntry D m t ab.1 ab.2) ^ 2 := by
    intro ab hab
    obtain ⟨σ, hσ, p, hp, h1, h2⟩ := tb_scale_witness R₀ P ht0 hr hab
    have hprod := (Finset.mem_product.mp (Finset.mem_filter.mp hab).1)
    have ha1 : ab.1 ∈ closedBall (0 : Phase) (2 * R₀ + 4) := hC ab.1 hprod.1
    have ha2 : ab.2 ∈ closedBall (0 : Phase) (2 * R₀ + 4) := hC ab.2 hprod.2
    have hA : cM * (1 / (m : ℝ)) ^ 3 ≤ ∫ z, bumpAt m ab.1 z ∂(vlasovMeasure f 0) :=
      tb_mass_ge h hR₀ hμpos.le hlow hm ha1
    have hB : cM * (1 / (m : ℝ)) ^ 3 ≤ ∫ z, bumpAt m ab.2 z ∂(vlasovMeasure f 0) :=
      tb_mass_ge h hR₀ hμpos.le hlow hm ha2
    have hcm : 2 / (m : ℝ) ≤ P.c₂ * r := hcr
    have hent := tb_entry_lower D h P.hc₀ P.hc₂ P.ht₁T P.stable ⟨ht0, htt⟩ (hJm t ⟨ht0, htt⟩)
      hσ ⟨hr, hrt⟩ hm hcm hp h1 h2
    have hX0 : 0 ≤ cM * (1 / (m : ℝ)) ^ 3 := by positivity
    have h1' : P.c₀ / r * (cM * (1 / (m : ℝ)) ^ 3) ≤ P.c₀ / r * (∫ z, bumpAt m ab.1 z ∂(vlasovMeasure f 0)) :=
      mul_le_mul_of_nonneg_left hA (div_nonneg P.hc₀.le hr.le)
    have hnn : 0 ≤ P.c₀ / r * (∫ z, bumpAt m ab.1 z ∂(vlasovMeasure f 0)) :=
      le_trans (mul_nonneg (div_nonneg P.hc₀.le hr.le) hX0) h1'
    have hQle : Q ≤ tbEntry D m t ab.1 ab.2 := by
      rw [hQ]
      calc P.c₀ / r * (cM * (1 / (m : ℝ)) ^ 3 * (cM * (1 / (m : ℝ)) ^ 3))
          = (P.c₀ / r * (cM * (1 / (m : ℝ)) ^ 3)) * (cM * (1 / (m : ℝ)) ^ 3) := by ring
        _ ≤ (P.c₀ / r * (∫ z, bumpAt m ab.1 z ∂(vlasovMeasure f 0))) *
            (∫ z, bumpAt m ab.2 z ∂(vlasovMeasure f 0)) :=
            mul_le_mul h1' hB hX0 hnn
        _ = P.c₀ / r * (∫ z, bumpAt m ab.1 z ∂(vlasovMeasure f 0)) *
            (∫ z, bumpAt m ab.2 z ∂(vlasovMeasure f 0)) := rfl
        _ ≤ tbEntry D m t ab.1 ab.2 := hent
    exact pow_le_pow_left₀ hQ0 hQle 2
  have hsum_le : (S.card : ℝ) * W ≤ ∑ ab ∈ S, (tbEntry D m t ab.1 ab.2) ^ 2 := by
    have := Finset.card_nsmul_le_sum S (fun ab => (tbEntry D m t ab.1 ab.2) ^ 2) (Q ^ 2) hentry
    rw [nsmul_eq_mul, hQsq] at this
    exact this
  have hKZ : 0 < K * Z := mul_pos hKpos hZpos
  have key : cv * P.c₀ ^ 2 * cM ^ 4 / K * t = (cv * (t * r ^ 2)) * W / (K * Z) := by
    rw [hW]; field_simp <;> ring
  calc cv * P.c₀ ^ 2 * cM ^ 4 / K * t = (cv * (t * r ^ 2)) * W / (K * Z) := key
    _ ≤ (S.card : ℝ) * W := by
        rw [div_le_iff₀ hKZ]
        nlinarith [mul_le_mul_of_nonneg_right hcount' hWnn]
    _ ≤ ∑ ab ∈ S, (tbEntry D m t ab.1 ab.2) ^ 2 := hsum_le

set_option maxHeartbeats 600000 in
/-- The Frobenius lower bound (brief File 4, `tb_frob`). -/
theorem tb_frob (h : PathLossProfile T f) (P : TbData D)
    (hJm : ∀ t ∈ Ioc 0 P.t₁, AEStronglyMeasurable
      (fun p : Phase × Phase => J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ t ∈ Icc ((m : ℝ) ^ (-(1 / 2 : ℝ))) P.t₁,
        c * t * Real.log m ≤
          ∑ a ∈ tbCentres R₀ m, ∑ b ∈ tbCentres R₀ m, (tbEntry D m t a b) ^ 2 := by
  obtain ⟨R₀, hR₀, hsub⟩ := tb_tbS_subset h P
  obtain ⟨cs, hcs, hscale⟩ := tb_scale_sum h P hR₀ hsub hJm
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  set L : ℝ := min P.c₁ (1 / 64) with hL
  have hLpos : 0 < L := lt_min P.hc₁ (by norm_num)
  have hLc1 : L ≤ P.c₁ := min_le_left _ _
  have hL64 : L ≤ 1 / 64 := min_le_right _ _
  set K : ℝ := max (4 / P.c₂) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKc : 4 / P.c₂ ≤ K := le_max_left _ _
  have hKpos : 0 < K := by linarith
  have hc2K : 4 ≤ P.c₂ * K := by
    have e : P.c₂ * (4 / P.c₂) = 4 := by have := P.hc₂.ne'; field_simp
    have := mul_le_mul_of_nonneg_left hKc P.hc₂.le
    linarith
  set Yc : ℝ := 4 * (|Real.log K| + |Real.log L| + Real.log 16) with hYc
  refine ⟨R₀, hR₀, cs / (4 * Real.log 16),
    div_pos hcs (mul_pos (by norm_num) hlog16), ⌈Real.exp Yc⌉₊ + 1, ?_⟩
  intro m hm t ht
  have hm1 : 1 ≤ m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmexp : Real.exp Yc ≤ m := by
    have h1 : (⌈Real.exp Yc⌉₊ : ℝ) + 1 ≤ m := by exact_mod_cast hm
    have h2 := Nat.le_ceil (Real.exp Yc)
    linarith
  have hlogm : Yc ≤ Real.log m := by
    rw [← Real.log_exp Yc]; exact Real.log_le_log (Real.exp_pos _) hmexp
  have ht0 : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hmR _) ht.1
  have ht_mem : t ∈ Ioc 0 P.t₁ := ⟨ht0, ht.2⟩
  have hlogt : -(1 / 2 : ℝ) * Real.log m ≤ Real.log t := by
    have e := Real.log_rpow hmR (-(1 / 2 : ℝ))
    rw [← e]
    exact Real.log_le_log (Real.rpow_pos_of_pos hmR _) ht.1
  set r0 : ℝ := K / m with hr0
  have hr0pos : 0 < r0 := div_pos hKpos hmR
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊L * t / r0⌋₊ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = Nat.log 16 N := ⟨_, rfl⟩
  have hxN : (N : ℝ) ≤ L * t / r0 := by rw [hN]; exact Nat.floor_le (by positivity)
  have hxN' : L * t / r0 < (N : ℝ) + 1 := by rw [hN]; exact Nat.lt_floor_add_one _
  -- admissibility of the scales `r_j = 16^j r0`, `j < J`
  have hadm : ∀ j < J, 0 < (16 : ℝ) ^ j * r0 ∧ (16 : ℝ) ^ j * r0 ≤ P.c₁ * t ∧
      (16 : ℝ) ^ j * r0 ≤ t / 64 ∧ 2 / (m : ℝ) ≤ P.c₂ * ((16 : ℝ) ^ j * r0) := by
    intro j hj
    have hNne : N ≠ 0 := by
      intro h0
      have : J = 0 := by rw [hJ, h0, Nat.log_zero_right]
      omega
    have hpow : 16 ^ (j + 1) ≤ N := by
      have h1 : 16 ^ (j + 1) ≤ 16 ^ J := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact le_trans h1 (by rw [hJ]; exact Nat.pow_log_le_self 16 hNne)
    have hpowR : (16 : ℝ) ^ (j + 1) ≤ N := by exact_mod_cast hpow
    have hNr : (N : ℝ) * r0 ≤ L * t := by
      have := mul_le_mul_of_nonneg_right hxN hr0pos.le
      rwa [div_mul_cancel₀ _ hr0pos.ne'] at this
    have hjr : (16 : ℝ) ^ j * r0 * 16 ≤ L * t := by
      have := mul_le_mul_of_nonneg_right hpowR hr0pos.le
      rw [pow_succ] at this
      nlinarith
    have hpos : 0 < (16 : ℝ) ^ j * r0 := by positivity
    have ht' : 0 < t := ht0
    have hLt1 : L * t ≤ P.c₁ * t := mul_le_mul_of_nonneg_right hLc1 ht0.le
    have hLt2 : L * t ≤ 1 / 64 * t := mul_le_mul_of_nonneg_right hL64 ht0.le
    refine ⟨hpos, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · have h1 : r0 ≤ (16 : ℝ) ^ j * r0 :=
        le_mul_of_one_le_left hr0pos.le (one_le_pow₀ (by norm_num))
      have h2 : 4 / (m : ℝ) ≤ P.c₂ * r0 := by
        rw [hr0, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hc2K hmR.le
      have h3 : 2 / (m : ℝ) ≤ 4 / (m : ℝ) := by gcongr; norm_num
      have h4 : P.c₂ * r0 ≤ P.c₂ * ((16 : ℝ) ^ j * r0) := mul_le_mul_of_nonneg_left h1 P.hc₂.le
      linarith
  have hdisj : ((Finset.range J : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j => tbScaleSet R₀ P m t ((16 : ℝ) ^ j * r0)) := by
    have key : ∀ a b : ℕ, a < b → b < J →
        Disjoint (tbScaleSet R₀ P m t ((16 : ℝ) ^ a * r0))
          (tbScaleSet R₀ P m t ((16 : ℝ) ^ b * r0)) := by
      intro a b hab hbJ
      obtain ⟨ha1, ha2, ha3, ha4⟩ := hadm a (lt_trans hab hbJ)
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hadm b hbJ
      have hpow : (16 : ℝ) ^ (a + 1) ≤ 16 ^ b := pow_le_pow_right₀ (by norm_num) hab
      have e : (16 : ℝ) ^ (a + 1) = 16 * 16 ^ a := by ring
      have hp16 : 0 < (16 : ℝ) ^ a * r0 := by positivity
      have e2 : (16 : ℝ) ^ (a + 1) * r0 = 16 * ((16 : ℝ) ^ a * r0) := by rw [e]; ring
      have e3 := mul_le_mul_of_nonneg_right hpow hr0pos.le
      exact tb_scale_disjoint R₀ P hm1 ht_mem ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ha4 hb4
        (by linarith)
    intro i hi j hj hij
    have hi' : i < J := Finset.mem_range.mp hi
    have hj' : j < J := Finset.mem_range.mp hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact key i j hlt hj'
    · exact (key j i hlt hi').symm
  have hsub_prod : (Finset.range J).biUnion (fun j => tbScaleSet R₀ P m t ((16 : ℝ) ^ j * r0))
      ⊆ tbCentres R₀ m ×ˢ tbCentres R₀ m := by
    intro ab hab
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hab
    unfold tbScaleSet tbCountSet at hj
    exact (Finset.filter_subset _ _) hj
  have hbi : ∑ ab ∈ (Finset.range J).biUnion (fun j => tbScaleSet R₀ P m t ((16 : ℝ) ^ j * r0)),
      (tbEntry D m t ab.1 ab.2) ^ 2 =
      ∑ j ∈ Finset.range J, ∑ ab ∈ tbScaleSet R₀ P m t ((16 : ℝ) ^ j * r0),
        (tbEntry D m t ab.1 ab.2) ^ 2 := Finset.sum_biUnion hdisj
  have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_prod
    (f := fun ab : Phase × Phase => (tbEntry D m t ab.1 ab.2) ^ 2) (fun _ _ _ => sq_nonneg _)
  have hprod : ∑ a ∈ tbCentres R₀ m, ∑ b ∈ tbCentres R₀ m, (tbEntry D m t a b) ^ 2 =
      ∑ ab ∈ tbCentres R₀ m ×ˢ tbCentres R₀ m, (tbEntry D m t ab.1 ab.2) ^ 2 := by
    rw [Finset.sum_product]
  have hJsum : ∑ j ∈ Finset.range J, cs * t ≤
      ∑ j ∈ Finset.range J, ∑ ab ∈ tbScaleSet R₀ P m t ((16 : ℝ) ^ j * r0),
        (tbEntry D m t ab.1 ab.2) ^ 2 :=
    Finset.sum_le_sum fun j hj => by
      obtain ⟨ha1, ha2, ha3, ha4⟩ := hadm j (Finset.mem_range.mp hj)
      exact hscale m hm1 t ht_mem _ ha1 ha2 ha3 ha4
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hJsum
  -- the logarithmic count of scales
  have hLt : 0 < L * t := mul_pos hLpos ht0
  have hlt16 : L * t / r0 < (16 : ℝ) ^ (J + 1) := by
    have h1 : N < 16 ^ (Nat.log 16 N).succ := Nat.lt_pow_succ_log_self (by norm_num) N
    rw [← hJ] at h1
    have h2 : (N : ℝ) + 1 ≤ (16 : ℝ) ^ (J + 1) := by
      have : N + 1 ≤ 16 ^ (J + 1) := h1
      exact_mod_cast this
    linarith [hxN']
  have hlog1 : Real.log (L * t / r0) < ((J : ℝ) + 1) * Real.log 16 := by
    have := Real.log_lt_log (div_pos hLt hr0pos) hlt16
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have hlog2 : Real.log (L * t / r0) = Real.log L + Real.log t + Real.log m - Real.log K := by
    have e : L * t / r0 = L * t * m / K := by
      rw [hr0]; field_simp
    have hLtm : L * t * m ≠ 0 := (mul_pos hLt hmR).ne'
    rw [e, Real.log_div hLtm hKpos.ne', Real.log_mul hLt.ne' hmR.ne',
      Real.log_mul hLpos.ne' ht0.ne']
  have hlogsum : (1 / 4 : ℝ) * Real.log m ≤ (J : ℝ) * Real.log 16 := by
    have h1 := hlog1
    rw [hlog2] at h1
    have hA := le_abs_self (Real.log K)
    have hB := neg_le_abs (Real.log L)
    have hC : |Real.log K| + |Real.log L| + Real.log 16 ≤ (1 / 4 : ℝ) * Real.log m := by
      have : Yc ≤ Real.log m := hlogm
      rw [hYc] at this
      linarith
    linarith [hlogt, hA, hB, hC, h1]
  have hlogm4 : Real.log m ≤ 4 * ((J : ℝ) * Real.log 16) := by linarith [hlogsum]
  have hcoef : 0 ≤ cs / (4 * Real.log 16) * t :=
    mul_nonneg (div_nonneg hcs.le (mul_pos (by norm_num) hlog16).le) ht0.le
  calc cs / (4 * Real.log 16) * t * Real.log m
      ≤ cs / (4 * Real.log 16) * t * (4 * ((J : ℝ) * Real.log 16)) :=
        mul_le_mul_of_nonneg_left hlogm4 hcoef
    _ = (J : ℝ) * (cs * t) := by
        have := hlog16.ne'
        field_simp
    _ ≤ ∑ j ∈ Finset.range J, ∑ ab ∈ tbScaleSet R₀ P m t ((16 : ℝ) ^ j * r0),
        (tbEntry D m t ab.1 ab.2) ^ 2 := hJsum
    _ = ∑ ab ∈ (Finset.range J).biUnion (fun j => tbScaleSet R₀ P m t ((16 : ℝ) ^ j * r0)),
        (tbEntry D m t ab.1 ab.2) ^ 2 := hbi.symm
    _ ≤ ∑ ab ∈ tbCentres R₀ m ×ˢ tbCentres R₀ m, (tbEntry D m t ab.1 ab.2) ^ 2 := hle1
    _ = ∑ a ∈ tbCentres R₀ m, ∑ b ∈ tbCentres R₀ m, (tbEntry D m t a b) ^ 2 := hprod.symm

end RieszChaos
