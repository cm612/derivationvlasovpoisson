module

public import ChaosF.Section2.Proofs.LikLikelihoodTransfer
public import ChaosF.Section2.Proofs.LikRateBias
public import ChaosF.Section2.Proofs.LikRateEqScoreSum
public import RepulsiveChaos.Blocks.Launch.Cap

/-! # Part F, Section 2: the speed cap (`speed_cap`, `Coulomb-739.tex` L440-442, node F-L3)

Proof of `speed_cap` for the core force `K = coreForce ζ (coreRadius β N)`.  The velocities are `N^{2β}`-Lipschitz along the
flow (`|F_i| ≤ 8 N²`), so a speed above `C' p` at a time `t ≤ σ` gives a speed above `C' p / 2` at the mesh time
`⌊t N⁴⌋ / N⁴ ≤ t` (which is `≤ σ`).  Over the mesh (`T N⁴ + 2` times) the change of density `likelihood_transfer` and the one-particle
tail `repulsive_single_tail` give the bound.  Helper prefix `sc_`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The core force is in the class `General.FlowKernel` (radius `ε > 0`); it is the barrier formula with `σ = sigmaStar`. -/
lemma sc_core_flowKernel (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) :
    General.FlowKernel (coreForce ζ ε) :=
  ChaosF.BarrierProofs.bf_barrierForce_of_formula (coreForce ζ ε) sigmaStar
    (by unfold sigmaStar eta; norm_num) (by unfold sigmaStar eta; norm_num) ζ hζ ε hε.le
    (fun x => by
      rw [if_neg hε.ne']
      unfold coreForce coreProfile
      rfl)

/-- A particle force is bounded by the bound `M` of the kernel. -/
lemma sc_force_le {K : Pos → Pos} {M : ℝ} (hM0 : 0 ≤ M) (hK : ∀ x, ‖K x‖ ≤ M) {N : ℕ} (hN : 1 ≤ N)
    (Z : Config N) (i : Fin N) : ‖CoulombCutoff.particleForce K Z i‖ ≤ M := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hS : ‖∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1)‖ ≤ (N:ℝ) * M := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ M (fun j _ => hK _)).trans ?_
    rw [nsmul_eq_mul]
    have hc : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      have h1 := Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := i)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right hc hM0
  unfold CoulombCutoff.particleForce
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN0.le)]
  calc (N:ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1)‖ ≤ (N:ℝ)⁻¹ * ((N:ℝ) * M) :=
        mul_le_mul_of_nonneg_left hS (inv_nonneg.2 hN0.le)
    _ = M := by field_simp

/-- The velocities of the flow are `M`-Lipschitz in time, for any kernel bounded by `M`. -/
lemma sc_vel_lip {K : Pos → Pos} {M : ℝ} (hM0 : 0 ≤ M) (hK : ∀ x, ‖K x‖ ≤ M) {N : ℕ} (hN : 1 ≤ N)
    (Z : Config N) (i : Fin N) (s t : ℝ) :
    ‖(General.flow K t Z i).2 - (General.flow K s Z i).2‖ ≤ M * ‖t - s‖ := by
  by_cases hZ : Z ∈ General.goodInitial K
  · have hd : ∀ u : ℝ, HasDerivAt (fun u => (General.flow K u Z i).2)
        (CoulombCutoff.particleForce K (General.flow K u Z) i) u := fun u =>
      (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (lk_ld_flow_hasDerivAt hZ u i)
    exact Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ)) (f := fun u => (General.flow K u Z i).2) (C := M)
      (fun x _ => (hd x).differentiableAt)
      (fun x _ => by rw [(hd x).deriv]; exact sc_force_le hM0 hK hN (General.flow K x Z) i)
      convex_univ (mem_univ s) (mem_univ t)
  · have hfl : ∀ u, General.flow K u Z = Z := fun u => by simp [General.flow, hZ]
    simp only [hfl, sub_self, norm_zero]
    exact mul_nonneg hM0 (norm_nonneg _)

/-- The core force is bounded by `8 N²` for `β ≤ 1`, `N ≥ 1`. -/
lemma sc_core_bound (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {β : ℝ} (hβ : β ≤ 1) {N : ℕ} (hN : 1 ≤ N) (x : Pos) :
    ‖coreForce ζ (coreRadius β N) x‖ ≤ 8 * (N:ℝ)^2 := by
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hε : 0 < coreRadius β N := lk_sc_pos β hN
  refine (lk_rb_core_bound hζ hε x).trans ?_
  have hinv : (N:ℝ)⁻¹ ≤ coreRadius β N := by
    have h : (N:ℝ)^(-1:ℝ) ≤ coreRadius β N := Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
    rwa [Real.rpow_neg_one] at h
  have hpos : 0 < (N:ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hsq : ((N:ℝ)⁻¹)^2 ≤ (coreRadius β N)^2 := pow_le_pow_left₀ hpos.le hinv 2
  calc 8 / (coreRadius β N)^2 ≤ 8 / ((N:ℝ)⁻¹)^2 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hpos 2) hsq
    _ = 8 * (N:ℝ)^2 := by rw [inv_pow, div_inv_eq_mul]

/-- The exponential beats any polynomial in `N` along the likelihood scale `p = N^{100315 η}`. -/
lemma sc_exp_poly {K : ℝ} (hK : 0 ≤ K) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → K * (N:ℝ)^5 ≤ Real.exp (likelihoodScale N) := by
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = 50 * (100315 * eta) - 5 := ⟨_, rfl⟩
  have he : 0 < e := by rw [he_def]; unfold eta; norm_num
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (Nat.factorial 50 : ℝ) * K := ⟨_, rfl⟩
  have hL : 0 ≤ L := by rw [hLdef]; exact mul_nonneg (by positivity) hK
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = L ^ e⁻¹ := ⟨_, rfl⟩
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge q
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0:ℝ) < N := by linarith
  have hNq : q ≤ (N:ℝ) := le_trans hN₁ (by exact_mod_cast (le_trans (le_max_left _ _) hN))
  have hqe : q ^ e = L := by rw [hqdef]; exact Real.rpow_inv_rpow hL he.ne'
  have hLe : L ≤ (N:ℝ) ^ e := by
    have hq0 : 0 ≤ q := by rw [hqdef]; exact Real.rpow_nonneg hL _
    have h := Real.rpow_le_rpow hq0 hNq he.le
    rw [hqe] at h
    exact h
  have hpow50 : ((N:ℝ)^(100315 * eta))^(50:ℕ) = (N:ℝ)^(5:ℝ) * (N:ℝ)^e := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
    congr 1
    rw [he_def]; push_cast; ring
  have h5 : (N:ℝ)^(5:ℝ) = (N:ℝ)^5 := by exact_mod_cast Real.rpow_natCast (N:ℝ) 5
  have hfpos : (0:ℝ) < (Nat.factorial 50 : ℝ) := by positivity
  have hkey : K * (N:ℝ)^5 * (Nat.factorial 50 : ℝ) ≤ ((N:ℝ)^(100315 * eta))^(50:ℕ) := by
    rw [hpow50, h5]
    have e1 : K * (N:ℝ)^5 * (Nat.factorial 50 : ℝ) = (N:ℝ)^5 * L := by rw [hLdef]; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left hLe (by positivity)
  have hfac := Real.pow_div_factorial_le_exp (x := (N:ℝ)^(100315 * eta)) (by positivity) 50
  have h2 : K * (N:ℝ)^5 ≤ ((N:ℝ)^(100315 * eta))^(50:ℕ) / (Nat.factorial 50 : ℝ) := by
    rw [le_div_iff₀ hfpos]
    exact hkey
  unfold likelihoodScale
  exact h2.trans hfac

/-- The one-particle tail under `productLaw`: the probability that some velocity exceeds `R` is at most `N` times
`|C| e^{-cR/2}` times the finite constant `∫ e^{-c(|x|+|v|)/2}`. -/
lemma sc_tail_mass {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ Icc 0 T) (N : ℕ) (R : ℝ) :
    productLaw f t N {Y : Config N | ∃ i, R < ‖(Y i).2‖} ≤
      ENNReal.ofReal ((N:ℝ) * (|C| * Real.exp (-(c/2)*R) *
        (∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(c/2)*(‖z.1‖+‖z.2‖)))).toReal)) := by
  have hrf : RepulsiveData T pad C c f := hf.toRepulsive
  have hIt : (∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(c/2)*(‖z.1‖+‖z.2‖)))) ≠ ⊤ := by
    have h := RepulsiveChaos.phase_exp_lintegral_lt_top (κ := c/2) (by linarith [hf.c_pos])
    simp only [← neg_mul] at h
    exact h.ne
  have := RepulsiveChaos.repulsive_isProb hrf ht
  set I := (∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(c/2)*(‖z.1‖+‖z.2‖)))) with hIdef
  set Q0 : ℝ := |C| * Real.exp (-(c/2)*R) with hQ0
  have hQ0nn : 0 ≤ Q0 := mul_nonneg (abs_nonneg C) (Real.exp_pos _).le
  have hterm : ∀ i : Fin N,
      productLaw f t N {Y : Config N | Y i ∈ {z : Phase | R < ‖z.2‖}} ≤ ENNReal.ofReal Q0 * I := by
    intro i
    have hsub : {z : Phase | R < ‖z.2‖} ⊆ {z : Phase | R < ‖z.1‖ + ‖z.2‖} :=
      fun z hz => lt_of_lt_of_le hz (le_add_of_nonneg_left (norm_nonneg z.1))
    have hm : productLaw f t N {Y : Config N | Y i ∈ {z : Phase | R < ‖z.2‖}} =
        (volume.withDensity fun z => ENNReal.ofReal (f t z)) {z : Phase | R < ‖z.2‖} :=
      RepulsiveChaos.pi_coord_marginal (volume.withDensity fun z => ENNReal.ofReal (f t z)) i _
    rw [hm]
    exact (measure_mono hsub).trans (RepulsiveChaos.repulsive_single_tail hrf ht)
  calc productLaw f t N {Y : Config N | ∃ i, R < ‖(Y i).2‖}
      ≤ productLaw f t N (⋃ i : Fin N, {Y : Config N | Y i ∈ {z : Phase | R < ‖z.2‖}}) :=
        measure_mono fun Y hY => by
          obtain ⟨i, hi⟩ := hY
          exact mem_iUnion.2 ⟨i, hi⟩
    _ ≤ ∑ i : Fin N, productLaw f t N {Y : Config N | Y i ∈ {z : Phase | R < ‖z.2‖}} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal Q0 * I := Finset.sum_le_sum fun i _ => hterm i
    _ = ENNReal.ofReal ((N:ℝ) * (Q0 * I.toReal)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul hQ0nn, ENNReal.ofReal_toReal hIt,
          ENNReal.ofReal_natCast]

/-- **F-L3**, speed cap (L440-442), for the core force.  The constant `C'` depends on `c, a, B` only. -/
theorem speed_cap_proof (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad C c a B : ℝ) (ha : 0 < a) (hB : 0 < B) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, ChaosData T pad C c f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      productLaw f 0 N {Z : Config N | ∃ t ∈ Icc 0 (General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z),
          ∃ i, C' * likelihoodScale N < ‖(General.flow (coreForce ζ (coreRadius β N)) t Z i).2‖} ≤
        ENNReal.ofReal (Real.exp (-a * likelihoodScale N)) := by
  by_cases hc : 0 < c
  swap
  · exact ⟨1, one_pos, 0, fun _ _ _ hf _ _ _ => (hc hf.c_pos).elim⟩
  set C' : ℝ := 4 * (a + B + 1) / c with hC'def
  have hC' : 0 < C' := div_pos (by linarith) hc
  have hcC : c * C' = 4 * (a + B + 1) := by rw [hC'def]; field_simp
  set I : ℝ := (∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(c/2)*(‖z.1‖+‖z.2‖)))).toReal with hIdef
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  obtain ⟨N₁, hN₁⟩ := sc_exp_poly (K := (|T| + 2) * |C| * I)
    (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg C)) hI0)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (16 / C')
  refine ⟨C', hC', max N₁ (max N₂ 2), fun β hβ f hf N hN hN2 => ?_⟩
  have hN₁' : N₁ ≤ N := le_trans (le_max_left N₁ (max N₂ 2)) hN
  have hN₂' : N₂ ≤ N := le_trans (le_trans (le_max_left N₂ 2) (le_max_right N₁ (max N₂ 2))) hN
  have hN1 : 1 ≤ N := by omega
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0:ℝ) < N := by linarith
  have hT : 0 < T := hf.T_pos
  have hβ' : 7/10 ≤ β ∧ β ≤ 739/1000 := hβ
  have hβ1 : β ≤ 1 := by linarith [hβ'.2]
  have hp1 : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow hNr (by unfold eta; norm_num)
  have hKfk : General.FlowKernel (coreForce ζ (coreRadius β N)) :=
    sc_core_flowKernel ζ hζ (lk_sc_pos β hN1)
  have hKb : ∀ x : Pos, ‖coreForce ζ (coreRadius β N) x‖ ≤ 8 * (N:ℝ)^2 :=
    fun x => sc_core_bound ζ hζ hβ1 hN1 x
  set K := coreForce ζ (coreRadius β N) with hKdef
  set p := likelihoodScale N with hpdef
  have h4 : (0:ℝ) < (N:ℝ)^4 := by positivity
  have hH : 0 < B * p := mul_pos hB (by linarith)
  have hst := stopTime_facts_proof hKfk hH hf hN1
  have hσI : ∀ Z : Config N, General.stopTime K f T (B * p) Z ∈ Icc 0 T := hst.2.1
  set R : ℝ := C' * p / 2 with hRdef
  set Q : ℝ := |C| * Real.exp (-(c/2)*R) * I with hQdef
  set X : ℝ := Real.exp (B * p) * ((N:ℝ) * Q) with hXdef
  set M : ℕ := ⌈T * (N:ℝ)^4⌉₊ with hMdef
  set A : Set (Config N) := {Y : Config N | ∃ i, R < ‖(Y i).2‖} with hAdef
  set Eset : ℕ → Set (Config N) := fun l => {Z : Config N |
      min T ((l:ℝ)/(N:ℝ)^4) ≤ General.stopTime K f T (B * p) Z ∧
        General.flow K (min T ((l:ℝ)/(N:ℝ)^4)) Z ∈ A} with hEdef
  -- the change of density on each mesh time
  have hpiece : ∀ l : ℕ, productLaw f 0 N (Eset l) ≤ ENNReal.ofReal X := by
    intro l
    have hs : min T ((l:ℝ)/(N:ℝ)^4) ∈ Icc (0:ℝ) T :=
      ⟨le_min hT.le (by positivity), min_le_left _ _⟩
    have h1 := likelihood_transfer_proof hKfk hH hf hN1 hs A
    have h2 := sc_tail_mass hf hs N R
    calc productLaw f 0 N (Eset l)
        ≤ ENNReal.ofReal (Real.exp (B * p)) * productLaw f (min T ((l:ℝ)/(N:ℝ)^4)) N A := h1
      _ ≤ ENNReal.ofReal (Real.exp (B * p)) * ENNReal.ofReal ((N:ℝ) * Q) :=
          mul_le_mul_of_nonneg_left h2 bot_le
      _ = ENNReal.ofReal X := by rw [hXdef, ENNReal.ofReal_mul (Real.exp_pos _).le]
  -- the mesh covers the event
  have hcover : {Z : Config N | ∃ t ∈ Icc 0 (General.stopTime K f T (B * p) Z),
      ∃ i, C' * p < ‖(General.flow K t Z i).2‖} ⊆ ⋃ l ∈ Finset.range (M + 1), Eset l := by
    rintro Z ⟨t, ht, i, hi⟩
    have htT : t ≤ T := ht.2.trans (hσI Z).2
    have hl1 : ((⌊t * (N:ℝ)^4⌋₊ : ℕ) : ℝ) ≤ t * (N:ℝ)^4 := Nat.floor_le (mul_nonneg ht.1 h4.le)
    have hl2 : t * (N:ℝ)^4 < ((⌊t * (N:ℝ)^4⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    obtain ⟨l, hldef⟩ : ∃ l : ℕ, l = ⌊t * (N:ℝ)^4⌋₊ := ⟨_, rfl⟩
    rw [← hldef] at hl1 hl2
    obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, s0 = (l:ℝ)/(N:ℝ)^4 := ⟨_, rfl⟩
    have hs0t : s0 ≤ t := by rw [hs0, div_le_iff₀ h4]; linarith
    have hts : t - s0 ≤ 1 / (N:ℝ)^4 := by
      have e : t - s0 = (t * (N:ℝ)^4 - l) / (N:ℝ)^4 := by rw [hs0]; field_simp
      rw [e]
      apply div_le_div_of_nonneg_right _ h4.le
      linarith
    have hmin : min T s0 = s0 := min_eq_right (hs0t.trans htT)
    have hlM : l < M + 1 := by
      have hlM' : (l:ℝ) ≤ (M:ℝ) := by
        have h1 : (l:ℝ) ≤ T * (N:ℝ)^4 := hl1.trans (mul_le_mul_of_nonneg_right htT h4.le)
        exact h1.trans (Nat.le_ceil _)
      have : l ≤ M := by exact_mod_cast hlM'
      omega
    have hvel := sc_vel_lip (K := K) (M := 8 * (N:ℝ)^2) (by positivity) hKb hN1 Z i s0 t
    have hC16 : 16 ≤ (N:ℝ) * C' := (div_le_iff₀ hC').1 (le_trans hN₂ (Nat.cast_le.2 hN₂'))
    have hNN : (N:ℝ) ≤ (N:ℝ)^2 := by nlinarith
    have h8 : 8 * (N:ℝ)^2 * (1 / (N:ℝ)^4) ≤ C' / 2 := by
      have e8 : 8 * (N:ℝ)^2 * (1 / (N:ℝ)^4) = 8 / (N:ℝ)^2 := by field_simp
      rw [e8, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hNN hC'.le]
    have hpC : C' ≤ C' * p := le_mul_of_one_le_right hC'.le hp1
    have hbig : 8 * (N:ℝ)^2 * ‖t - s0‖ ≤ C' * p / 2 := by
      rw [Real.norm_of_nonneg (by linarith)]
      calc 8 * (N:ℝ)^2 * (t - s0) ≤ 8 * (N:ℝ)^2 * (1 / (N:ℝ)^4) :=
            mul_le_mul_of_nonneg_left hts (by positivity)
        _ ≤ C' / 2 := h8
        _ ≤ C' * p / 2 := by linarith
    have hdiff : ‖(General.flow K t Z i).2 - (General.flow K s0 Z i).2‖ ≤ C' * p / 2 := hvel.trans hbig
    have htri := norm_sub_norm_le ((General.flow K t Z i).2) ((General.flow K s0 Z i).2)
    have hvs : C' * p / 2 < ‖(General.flow K s0 Z i).2‖ := by linarith
    refine Set.mem_iUnion₂.2 ⟨l, Finset.mem_range.2 hlM, ?_⟩
    show min T ((l:ℝ)/(N:ℝ)^4) ≤ General.stopTime K f T (B * p) Z ∧
      General.flow K (min T ((l:ℝ)/(N:ℝ)^4)) Z ∈ A
    rw [← hs0, hmin]
    exact ⟨hs0t.trans ht.2, ⟨i, hvs⟩⟩
  have hmeas : productLaw f 0 N {Z : Config N | ∃ t ∈ Icc 0 (General.stopTime K f T (B * p) Z),
      ∃ i, C' * p < ‖(General.flow K t Z i).2‖} ≤ ENNReal.ofReal (((M + 1 : ℕ) : ℝ) * X) := by
    calc productLaw f 0 N _ ≤ productLaw f 0 N (⋃ l ∈ Finset.range (M + 1), Eset l) := measure_mono hcover
      _ ≤ ∑ l ∈ Finset.range (M + 1), productLaw f 0 N (Eset l) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _l ∈ Finset.range (M + 1), ENNReal.ofReal X := Finset.sum_le_sum fun l _ => hpiece l
      _ = ENNReal.ofReal (((M + 1 : ℕ) : ℝ) * X) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine hmeas.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the real inequality
  have e1 : c / 2 * R = (a + B + 1) * p := by
    rw [hRdef]
    calc c / 2 * (C' * p / 2) = (c * C') * p / 4 := by ring
      _ = (a + B + 1) * p := by rw [hcC]; ring
  have eG : Real.exp (B * p) * Real.exp (-(c/2)*R) = Real.exp (-(a+1) * p) := by
    rw [← Real.exp_add]
    congr 1
    have e2 : -(c/2)*R = -(c/2*R) := by ring
    rw [e2, e1]; ring
  have hXeq : X = (N:ℝ) * (|C| * I) * Real.exp (-(a+1) * p) := by
    rw [hXdef, hQdef, ← eG]; ring
  set G : ℝ := Real.exp (-(a+1) * p) with hGdef
  have hG : 0 ≤ G := (Real.exp_pos _).le
  have hCI : 0 ≤ |C| * I := mul_nonneg (abs_nonneg C) hI0
  have hMle : ((M + 1 : ℕ) : ℝ) ≤ |T| * (N:ℝ)^4 + 2 := by
    have hTN : 0 ≤ T * (N:ℝ)^4 := mul_nonneg hT.le h4.le
    have h1 : (M:ℝ) < T * (N:ℝ)^4 + 1 := Nat.ceil_lt_add_one hTN
    have h2 : T * (N:ℝ)^4 ≤ |T| * (N:ℝ)^4 := mul_le_mul_of_nonneg_right (le_abs_self T) h4.le
    push_cast
    linarith
  have hN5 : (N:ℝ) ≤ (N:ℝ)^5 := le_self_pow₀ hNr (by norm_num)
  have hA5 : ((M + 1 : ℕ) : ℝ) * N ≤ (|T| + 2) * (N:ℝ)^5 := by
    have h1 : ((M + 1 : ℕ) : ℝ) * N ≤ (|T| * (N:ℝ)^4 + 2) * N :=
      mul_le_mul_of_nonneg_right hMle hN0.le
    have h2 : (|T| * (N:ℝ)^4 + 2) * N = |T| * (N:ℝ)^5 + 2 * N := by ring
    have h3 : (|T| + 2) * (N:ℝ)^5 = |T| * (N:ℝ)^5 + 2 * (N:ℝ)^5 := by ring
    have h4' : 0 ≤ |T| := abs_nonneg T
    nlinarith
  have hstep : ((M + 1 : ℕ) : ℝ) * X ≤ ((|T| + 2) * |C| * I * (N:ℝ)^5) * G := by
    rw [hXeq]
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA5 hCI) hG
    calc ((M + 1 : ℕ) : ℝ) * ((N:ℝ) * (|C| * I) * G)
        = (((M + 1 : ℕ) : ℝ) * N) * (|C| * I) * G := by ring
      _ ≤ ((|T| + 2) * (N:ℝ)^5) * (|C| * I) * G := hm
      _ = ((|T| + 2) * |C| * I * (N:ℝ)^5) * G := by ring
  have hN5e := hN₁ N hN₁'
  have hpe : Real.exp p * G = Real.exp (-a * p) := by
    rw [hGdef, ← Real.exp_add]
    congr 1
    ring
  have hfin : ((|T| + 2) * |C| * I * (N:ℝ)^5) * G ≤ Real.exp (-a * p) :=
    calc ((|T| + 2) * |C| * I * (N:ℝ)^5) * G ≤ Real.exp p * G := mul_le_mul_of_nonneg_right hN5e hG
      _ = Real.exp (-a * p) := hpe
  exact hstep.trans hfin

end ChaosF.Proofs
