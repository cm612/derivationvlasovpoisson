module
public import RepulsiveChaos.Restart.Repeated.Pointwise
public import RepulsiveChaos.Restart.Repeated.Lag
public import RepulsiveChaos.Restart.Repeated.Impulse
public import RepulsiveChaos.Restart.Pure.Clip
public import RepulsiveChaos.Restart.Shell.Defs
public import RepulsiveChaos.Infra.Product

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- Scalar algebra: the prefactor `N² (U/ell) q I` collapses to `C1 L (L D W + E Λ)`. -/
lemma visit_alg {N L r M C1 D V Vb B ball Λ : ℝ} (hN : 0 < N) (hL : 0 ≤ L) (hr : 0 < r)
    (hrM : r ≤ M) (hC1 : 0 ≤ C1) (hD : 0 ≤ D) (hV : 0 ≤ V) (hVb : 0 ≤ Vb) (hB : 0 ≤ B)
    (hball : 0 ≤ ball) (hΛ : 0 ≤ Λ) :
    N^2 * (N⁻¹ * L / M^2 * C1 * N⁻¹ *
      (L*r^2*D*(2*V+2) + 2*r⁻¹*(D*(L*(Vb*r^3)) + 12*B*(ball*r)^3*Λ)))
      ≤ C1*(L*(L*D*(2*V+2+2*Vb) + 24*B*ball^3*Λ)) := by
  have hM0 : 0 < M := lt_of_lt_of_le hr hrM
  have hN0 : N ≠ 0 := hN.ne'
  have hY : L*r^2*D*(2*V+2) + 2*r⁻¹*(D*(L*(Vb*r^3)) + 12*B*(ball*r)^3*Λ)
      = r^2*(L*D*(2*V+2+2*Vb) + 24*B*ball^3*Λ) := by
    field_simp
    ring
  rw [hY]
  have hN2 : N^2 * (N⁻¹ * N⁻¹) = 1 := by field_simp
  have hEq : N^2 * (N⁻¹ * L / M^2 * C1 * N⁻¹ * (r^2*(L*D*(2*V+2+2*Vb) + 24*B*ball^3*Λ)))
      = C1*(L*(r^2/M^2))*(L*D*(2*V+2+2*Vb) + 24*B*ball^3*Λ) * (N^2 * (N⁻¹ * N⁻¹)) := by
    ring
  rw [hEq, hN2, mul_one]
  have hZ : 0 ≤ L*D*(2*V+2+2*Vb) + 24*B*ball^3*Λ :=
    add_nonneg (mul_nonneg (mul_nonneg hL hD) (by linarith))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB) (pow_nonneg hball 3)) hΛ)
  have hratio : r^2/M^2 ≤ 1 :=
    (div_le_one (pow_pos hM0 2)).2 (pow_le_pow_left₀ hr.le hrM 2)
  calc C1*(L*(r^2/M^2))*(L*D*(2*V+2+2*Vb) + 24*B*ball^3*Λ)
      ≤ C1*(L*1)*(L*D*(2*V+2+2*Vb) + 24*B*ball^3*Λ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio hL) hC1) hZ
    _ = C1*(L*(L*D*(2*V+2+2*Vb) + 24*B*ball^3*Λ)) := by ring

/-- Scalar combination of the three lag/visit bounds into the final shape. -/
lemma final_comb {C1 W E κ logS L D S Λ X : ℝ} (hC1 : 0 ≤ C1) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (hκ : 0 ≤ κ) (hS : 1 ≤ logS) (hX0 : 0 ≤ X) (hX1 : S*L^2 ≤ X) (hD : D ≤ S)
    (hLΛ : L*Λ ≤ κ*logS*X) :
    C1*(L*(L*D*W + E*Λ)) ≤ (C1*W + C1*E*κ)*logS*X := by
  have hCW : 0 ≤ C1*W := mul_nonneg hC1 hW
  have h1 : C1*(L*(L*D*W + E*Λ)) = C1*W*(L^2*D) + C1*E*(L*Λ) := by ring
  have a3 : L^2*D ≤ X :=
    le_trans (mul_le_mul_of_nonneg_left hD (sq_nonneg L)) (by linarith [mul_comm S (L^2)])
  have h2 : C1*W*(L^2*D) ≤ C1*W*X := mul_le_mul_of_nonneg_left a3 hCW
  have h3 : C1*W*X ≤ C1*W*(logS*X) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hX0 hS) hCW
  have h4 : C1*E*(L*Λ) ≤ C1*E*(κ*logS*X) := mul_le_mul_of_nonneg_left hLΛ (mul_nonneg hC1 hE)
  calc C1*(L*(L*D*W + E*Λ)) = C1*W*(L^2*D) + C1*E*(L*Λ) := h1
    _ ≤ C1*W*(logS*X) + C1*E*(κ*logS*X) := add_le_add (h2.trans h3) h4
    _ = (C1*W + C1*E*κ)*logS*X := by ring

lemma lag_facts {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN1 : 1 ≤ N) (late : Bool) :
    0 ≤ lagStart δ N late ∧ lagStart δ N late ≤ lagEnd δ N late ∧
    radiusR δ N ≤ lagEnd δ N late ∧ 0 < lagEnd δ N late ∧ lagEnd δ N late ≤ avgTau δ N := by
  cases late
  · show (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ radiusR δ N ∧ radiusR δ N ≤ radiusR δ N ∧
      0 < radiusR δ N ∧ radiusR δ N ≤ avgTau δ N
    exact ⟨le_rfl, (radiusR_pos δ N hN1).le, le_rfl, radiusR_pos δ N hN1,
      radiusR_le_avgTau hδ hN1⟩
  · show 0 ≤ radiusR δ N ∧ radiusR δ N ≤ avgTau δ N ∧ radiusR δ N ≤ avgTau δ N ∧
      0 < avgTau δ N ∧ avgTau δ N ≤ avgTau δ N
    exact ⟨(radiusR_pos δ N hN1).le, radiusR_le_avgTau hδ hN1, radiusR_le_avgTau hδ hN1,
      avgTau_pos δ N hN1, le_rfl⟩

/-- Per-shell bound for an arbitrary integrand `A` obeying the RS1 bound. -/
lemma repeated_per_N (δ σ T pad Cdata cdata Csh ball Bt u₀ C1 M : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hball : 0 < ball) (hBt : 0 < Bt) (hu₀ : 0 < u₀)
    (hpad : 0 < pad) (hM : M = min (u₀/2) (pad/2)) (hC1 : 0 ≤ C1)
    (hTM : ∀ (f : ℝ → Phase → ℝ), RepulsiveData T pad Cdata cdata f →
      ∀ (φ : ℝ → ℝ → Phase → Phase), ReferenceFlow T pad f φ →
      (∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
        (CoulombCutoff.initialMeasure (f t)).map (φ s t) =
          CoulombCutoff.initialMeasure (f s)) →
      ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
      0 < s-t → s-t ≤ u₀ →
      ∀ (z : Phase) (y r : ℝ), 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {z' | ‖z.1-z'.1‖ ≤ y ∧ ‖(φ s t z).1-(φ s t z').1‖ ≤ r} ≤
        ENNReal.ofReal (Bt * min (min (y^3) (r^3)) (y^3*r^3/(s-t)^3)))
    {N : ℕ} (hNa : avgTau δ N ≤ M) (hNd : spacingD N ≤ u₀/2)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (b : ℝ) (late : Bool) (sh : RestartShell)
    (hsh : ShellSetting δ σ T pad Cdata cdata Csh N f φ b sh)
    (a : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc a T) (hD : b-a ≤ spacingD N) (back : Bool)
    {E : Type} [NormedAddCommGroup E] (A : Phase → Phase → E)
    (hAb : ∀ z z' : Phase, ‖A z z'‖ ≤ C1*(charge N*(b-a) +
      charge N*∫ u in a..b, (coreRadius δ N + ‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ))) :
    (N:ℝ)^2*(∫ z, ∫ z', (shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b z z' *
      ‖A z z'‖ ∂markLaw f b ∂markLaw f b) ≤
      (C1*(2*visitK Cdata cdata 1+2+2*visitK Cdata cdata ball) +
        C1*(24*Bt*ball^3)*(5+Real.log (1+1/ball))) *
        logScale N ^ (1:ℕ) * (spacingD N*(lagEnd δ N late)^2+radiusR δ N+
          avgTau δ N*spacingD N/radiusR δ N) := by
  have hf := hsh.data
  have hφ := hsh.flow
  have hN2 : 2 ≤ N := hsh.two_le
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr0 : 0 < sh.r := hsh.valid.1
  have hrR : sh.r ≤ radiusR δ N := hsh.valid.2.1
  have hr5 : (N:ℝ)^(-5:ℝ) ≤ sh.r := hsh.valid.2.2.1
  have hab : a ≤ b := hb.1
  have hD0 : 0 ≤ b - a := by linarith
  have hD1 : b - a ≤ 1 := hD.trans (spacingD_le_one_rs hN1)
  have hbW : b ∈ paddedWindow T pad :=
    Set.mem_Ioo.mpr ⟨by linarith [hb.1, ha.1], by linarith [hb.2]⟩
  have haW : a ∈ paddedWindow T pad :=
    Set.mem_Ioo.mpr ⟨by linarith [ha.1], by linarith [hb.2]⟩
  obtain ⟨hls0, hlsL, hRL, hLpos, hLavg⟩ := lag_facts hδ hN1 late
  have hMpos : 0 < M := by rw [hM]; exact lt_min (by linarith) (by linarith)
  have hMle1 : M ≤ pad/2 := by rw [hM]; exact min_le_right _ _
  have hMle2 : M ≤ u₀/2 := by rw [hM]; exact min_le_left _ _
  have hLM : lagEnd δ N late ≤ M := hLavg.trans hNa
  have hbM : b + M ∈ paddedWindow T pad :=
    Set.mem_Ioo.mpr ⟨by linarith [hb.1, ha.1], by linarith [hb.2]⟩
  have hbM' : b ≤ b + M := by linarith
  have hLu : lagEnd δ N late + (b-a) ≤ u₀ := by linarith
  haveI : IsProbabilityMeasure (markLaw f b) := (markLaw_facts hf b hbW).1
  have hε : 0 < coreRadius δ N := Real.rpow_pos_of_pos hNpos _
  have hc : 0 ≤ charge N := by unfold charge; positivity
  have hMr : sh.r ≤ max sh.r (coreRadius δ N) := le_max_left _ _
  have hM_ : 0 < max sh.r (coreRadius δ N) := lt_of_lt_of_le hr0 hMr
  have hQ : 0 ≤ shellU δ N sh.r / shellEll δ N late sh.r := by
    unfold shellU shellEll
    exact div_nonneg (div_nonneg (mul_nonneg hc hr0.le) (sq_nonneg _))
      (div_nonneg hr0.le hLpos.le)
  have hQeq : shellU δ N sh.r / shellEll δ N late sh.r =
      charge N * lagEnd δ N late / (max sh.r (coreRadius δ N))^2 := by
    unfold shellU shellEll
    have := hr0.ne'
    have := hLpos.ne'
    have := hM_.ne'
    field_simp
  have hconv : ∀ z z' : Phase, ∫ u in a..b, (coreRadius δ N + ‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ)
      = ∫ u in Icc a b, kerK φ (coreRadius δ N) a b b z z' u := by
    intro z z'
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc (fun u hu => (kerK_eq_of_mem hu).symm)
  have hA : ∀ z z' : Phase, ‖A z z'‖ ≤ C1*(charge N*(b-a) +
      charge N*∫ u in Icc a b, kerK φ (coreRadius δ N) a b b z z' u) := by
    intro z z'
    have h := hAb z z'
    rw [hconv z z'] at h
    exact h
  have hvb : ∀ z z' : Phase, 0 ≤ shellVisit δ N late sh.r ball φ b z z' ∧
      shellVisit δ N late sh.r ball φ b z z' ≤ lagEnd δ N late * sh.r^2 + 2 * (sh.r)⁻¹ *
        ∫ u' in Icc (lagStart δ N late) (lagEnd δ N late), jInd φ b M ball sh.r z z' u' :=
    fun z z' => shellVisit_bounds hφ δ N late hNpos hr0 (hrR.trans hRL) hLpos hbW hbM
      hls0 hlsL hLM z z'
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = (shellU δ N sh.r / shellEll δ N late sh.r) * C1 * charge N *
      (lagEnd δ N late * sh.r^2 * (b-a) * (2*visitK Cdata cdata 1 + 2) +
        2 * (sh.r)⁻¹ * ((b-a) * (lagEnd δ N late * (visitK Cdata cdata ball * sh.r^3)) +
          12 * Bt * (ball * sh.r)^3 * Real.log (1 + (b-a)/(ball*sh.r + lagStart δ N late)))) :=
    ⟨_, rfl⟩
  have key : ∀ z : Phase, ∫ z', (shellU δ N sh.r / shellEll δ N late sh.r) *
      shellVisit δ N late sh.r ball φ b z z' * ‖A z z'‖ ∂(markLaw f b) ≤ G := by
    intro z
    rw [hGdef]
    exact inner_bound hf hφ hBt (hTM f hf φ hφ.1 hφ.2) hball hr0 hε hc hQ hC1
      haW hbW hbM hab hls0 hlsL hLM hLu A (fun z z' => shellVisit δ N late sh.r ball φ b z z')
      hA (fun z z' => (hvb z z').1) (fun z z' => (hvb z z').2) z
  have houter : ∫ z, (∫ z', (shellU δ N sh.r / shellEll δ N late sh.r) *
      shellVisit δ N late sh.r ball φ b z z' * ‖A z z'‖ ∂(markLaw f b)) ∂(markLaw f b) ≤ G := by
    refine le_trans (integral_mono_of_nonneg
      (ae_of_all _ fun z => integral_nonneg fun z' =>
        mul_nonneg (mul_nonneg hQ (hvb z z').1) (norm_nonneg _))
      (integrable_const G) (ae_of_all _ key)) (le_of_eq ?_)
    simp
  have hΛ0 : 0 ≤ Real.log (1 + (b-a)/(ball*sh.r + lagStart δ N late)) := by
    apply Real.log_nonneg
    have : 0 ≤ (b-a)/(ball*sh.r + lagStart δ N late) :=
      div_nonneg hD0 (add_nonneg (mul_nonneg hball.le hr0.le) hls0)
    linarith
  have hRpos : 0 < radiusR δ N := radiusR_pos δ N hN1
  have hTpos : 0 < avgTau δ N := avgTau_pos δ N hN1
  have hTerm : 0 ≤ avgTau δ N * spacingD N / radiusR δ N :=
    div_nonneg (mul_nonneg hTpos.le (spacingD_nonneg N)) hRpos.le
  have hSL : 0 ≤ spacingD N * (lagEnd δ N late)^2 :=
    mul_nonneg (spacingD_nonneg N) (sq_nonneg _)
  have hX1 : spacingD N * (lagEnd δ N late)^2 ≤ spacingD N*(lagEnd δ N late)^2+radiusR δ N+
      avgTau δ N*spacingD N/radiusR δ N := by linarith
  have hX0 : 0 ≤ spacingD N*(lagEnd δ N late)^2+radiusR δ N+
      avgTau δ N*spacingD N/radiusR δ N := by linarith
  have hLΛ := lag_log_bound hδ hN2 late hball hD0 hD1 hD hr5 hr0
  have hfin : (N:ℝ)^2 * G ≤ (C1*(2*visitK Cdata cdata 1+2+2*visitK Cdata cdata ball) +
        C1*(24*Bt*ball^3)*(5+Real.log (1+1/ball))) *
        logScale N ^ (1:ℕ) * (spacingD N*(lagEnd δ N late)^2+radiusR δ N+
          avgTau δ N*spacingD N/radiusR δ N) := by
    rw [hGdef, hQeq, show charge N = (N:ℝ)⁻¹ from rfl, pow_one]
    have h1 := visit_alg hNpos hLpos.le hr0 hMr hC1 hD0 (visitK_nonneg Cdata cdata 1 zero_le_one)
      (visitK_nonneg Cdata cdata ball hball.le) hBt.le hball.le hΛ0
    have hW : 0 ≤ 2*visitK Cdata cdata 1+2+2*visitK Cdata cdata ball := by
      linarith [visitK_nonneg Cdata cdata 1 zero_le_one, visitK_nonneg Cdata cdata ball hball.le]
    have hE : 0 ≤ 24*Bt*ball^3 := mul_nonneg (mul_nonneg (by norm_num) hBt.le) (pow_nonneg hball.le 3)
    have hκ : 0 ≤ 5 + Real.log (1 + 1/ball) := by
      have : 0 ≤ Real.log (1 + 1/ball) := Real.log_nonneg (by linarith [one_div_pos.mpr hball])
      linarith
    have h2 := final_comb (C1 := C1) (W := 2*visitK Cdata cdata 1+2+2*visitK Cdata cdata ball)
      (E := 24*Bt*ball^3) (κ := 5+Real.log (1+1/ball)) (logS := logScale N) (L := lagEnd δ N late)
      (D := b-a) (S := spacingD N)
      (Λ := Real.log (1 + (b-a)/(ball*sh.r + lagStart δ N late)))
      (X := spacingD N*(lagEnd δ N late)^2+radiusR δ N+avgTau δ N*spacingD N/radiusR δ N)
      hC1 hW hE hκ (outer_logScale_one_le hN2) hX0 hX1 hD hLΛ
    exact le_trans h1 h2
  refine le_trans (mul_le_mul_of_nonneg_left houter (sq_nonneg (N:ℝ))) ?_
  exact hfin

/-- (RS5) The main term of `repeated_source_mass`. -/
theorem repeated_source_main_term (δ σ T pad Cdata cdata Csh ball B : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (hball : 0 < ball) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (b : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ b sh →
      ∀ a : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ spacingD N → ∀ back : Bool,
      (N:ℝ)^2*(∫ z, ∫ z', (shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b z z' *
        ‖impulseAtEnd δ σ N back f φ a b z z'‖ ∂markLaw f b ∂markLaw f b) ≤
        C*logScale N^K*(spacingD N*(lagEnd δ N late)^2+radiusR δ N+
          avgTau δ N*spacingD N/radiusR δ N) := by
  obtain ⟨C1, hC1, N1, hImpAll⟩ := impulse_norm_le δ σ T pad Cdata cdata hδ hδ' hσ hσ'
  obtain ⟨Bt, u₀, hBt, hu₀, hTM⟩ := two_time_mass T pad Cdata cdata
  have hℓ : 0 ≤ Real.log (1 + 1/ball) := Real.log_nonneg (by linarith [one_div_pos.mpr hball])
  have hCpos : 0 < C1*(2*visitK Cdata cdata 1+2+2*visitK Cdata cdata ball) +
      C1*(24*Bt*ball^3)*(5+Real.log (1+1/ball)) := by
    have hV0 : 0 ≤ visitK Cdata cdata 1 := visitK_nonneg Cdata cdata 1 zero_le_one
    have hVb0 : 0 ≤ visitK Cdata cdata ball := visitK_nonneg Cdata cdata ball hball.le
    have h1 : 0 < C1*(2*visitK Cdata cdata 1+2+2*visitK Cdata cdata ball) :=
      mul_pos hC1 (by linarith)
    have h2 : 0 ≤ C1*(24*Bt*ball^3)*(5+Real.log (1+1/ball)) :=
      mul_nonneg (mul_nonneg hC1.le (mul_nonneg (mul_nonneg (by norm_num) hBt.le)
        (pow_nonneg hball.le 3))) (by linarith)
    linarith
  rcases lt_or_ge 0 pad with hpad | hpad
  · obtain ⟨M, hM⟩ : ∃ M : ℝ, M = min (u₀/2) (pad/2) := ⟨_, rfl⟩
    have hMpos : 0 < M := by rw [hM]; exact lt_min (by linarith) (by linarith)
    obtain ⟨Na, hNa⟩ := outer_avgTau_eventually δ hδ' M hMpos
    obtain ⟨Nd, hNd⟩ := spacingD_eventually (η := u₀/2) (by linarith)
    refine ⟨_, hCpos, 1, N1 + Na + Nd + 2, ?_⟩
    intro N f φ b late sh hN hsh a ha hb hD back
    exact repeated_per_N δ σ T pad Cdata cdata Csh ball Bt u₀ C1 M hδ hδ' hball hBt hu₀ hpad hM
      hC1.le hTM (hNa N (by omega)) (hNd N (by omega)) f φ b late sh hsh a ha hb hD back
      (fun z z' => impulseAtEnd δ σ N back f φ a b z z')
      (fun z z' => hImpAll N (by omega) f hsh.data φ hsh.flow a b ha hb hD back z z')
  · refine ⟨_, hCpos, 1, 0, ?_⟩
    intro N f φ b late sh _ hsh
    exact absurd hsh.data.pad_pos (not_lt.mpr hpad)

/-- (RS6) Assembly of `repeated_source_mass`: pointwise `‖clip‖ ≤ ‖A‖` (RS2) and `U/ell I ≥ 0`
give the integrand bound, then RS5-type estimate. -/
theorem repeated_source_mass_assembly (δ σ T pad Cdata cdata Csh ball B : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCsh : 0 < Csh) (hball : 0 < ball) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ spacingD N →
    ∀ back late : Bool, ∀ sh : RestartShell, sh.Valid δ σ N Csh →
      let ell := shellEll δ N late sh.r
      let U := shellU δ N sh.r
      let I := shellVisit δ N late sh.r ball φ b
      let μ := markLaw f b
      (N:ℝ)^2*(∫ z, ∫ z', (U/ell)*I z z' *
        ‖clipImpulse ell (B*(spacingD N)^2) (impulseAtEnd δ σ N back f φ a b z z')‖ ∂μ ∂μ) ≤
        C*logScale N^K*(spacingD N*(lagEnd δ N late)^2+radiusR δ N+
          avgTau δ N*spacingD N/radiusR δ N) := by
  obtain ⟨C1, hC1, N1, hImpAll⟩ := impulse_norm_le δ σ T pad Cdata cdata hδ hδ' hσ hσ'
  obtain ⟨Bt, u₀, hBt, hu₀, hTM⟩ := two_time_mass T pad Cdata cdata
  have hℓ : 0 ≤ Real.log (1 + 1/ball) := Real.log_nonneg (by linarith [one_div_pos.mpr hball])
  have hCpos : 0 < C1*(2*visitK Cdata cdata 1+2+2*visitK Cdata cdata ball) +
      C1*(24*Bt*ball^3)*(5+Real.log (1+1/ball)) := by
    have hV0 : 0 ≤ visitK Cdata cdata 1 := visitK_nonneg Cdata cdata 1 zero_le_one
    have hVb0 : 0 ≤ visitK Cdata cdata ball := visitK_nonneg Cdata cdata ball hball.le
    have h1 : 0 < C1*(2*visitK Cdata cdata 1+2+2*visitK Cdata cdata ball) :=
      mul_pos hC1 (by linarith)
    have h2 : 0 ≤ C1*(24*Bt*ball^3)*(5+Real.log (1+1/ball)) :=
      mul_nonneg (mul_nonneg hC1.le (mul_nonneg (mul_nonneg (by norm_num) hBt.le)
        (pow_nonneg hball.le 3))) (by linarith)
    linarith
  rcases lt_or_ge 0 pad with hpad | hpad
  · obtain ⟨M, hM⟩ : ∃ M : ℝ, M = min (u₀/2) (pad/2) := ⟨_, rfl⟩
    have hMpos : 0 < M := by rw [hM]; exact lt_min (by linarith) (by linarith)
    obtain ⟨Na, hNa⟩ := outer_avgTau_eventually δ hδ' M hMpos
    obtain ⟨Nd, hNd⟩ := spacingD_eventually (η := u₀/2) (by linarith)
    refine ⟨_, hCpos, 1, N1 + Na + Nd + 2, ?_⟩
    intro f hf φ hφ N hN hN2 a b ha hb hD back late sh hvalid
    have hN1 : 1 ≤ N := by omega
    have hsh : ShellSetting δ σ T pad Cdata cdata Csh N f φ b sh :=
      ⟨hN2, hf, hφ, ⟨ha.1.trans hb.1, hb.2⟩, hvalid⟩
    have hLpos := (lag_facts hδ hN1 late).2.2.2.1
    have hell0 : 0 ≤ shellEll δ N late sh.r :=
      div_nonneg hvalid.1.le hLpos.le
    have hbnd : 0 ≤ B*(spacingD N)^2 := mul_nonneg hB.le (sq_nonneg _)
    exact repeated_per_N δ σ T pad Cdata cdata Csh ball Bt u₀ C1 M hδ hδ' hball hBt hu₀ hpad hM
      hC1.le hTM (hNa N (by omega)) (hNd N (by omega)) f φ b late sh hsh a ha hb hD back
      (fun z z' => clipImpulse (shellEll δ N late sh.r) (B*(spacingD N)^2)
        (impulseAtEnd δ σ N back f φ a b z z'))
      (fun z z' => (clip_norm_le _ _ hell0 hbnd _).trans
        (hImpAll N (by omega) f hf φ hφ a b ha hb hD back z z'))
  · refine ⟨_, hCpos, 1, 0, ?_⟩
    intro f hf
    exact absurd hf.pad_pos (not_lt.mpr hpad)

end RepulsiveChaos
