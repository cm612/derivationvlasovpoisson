module

public import ChaosF.Section7.Proofs.MkrMeanCondTool
public import ChaosF.Section7.Proofs.MkrMeanAmp
public import ChaosF.Section7.Proofs.MkrMeanScales
public import ChaosF.Section7.Proofs.MarkerMeasurable
public import ChaosF.Section7.Proofs.SignedIncrGateDen
public import ChaosF.Section7.Proofs.SignedIncrGateScales
public import ChaosF.Section6.Proofs.FrozenMeanConcreteJets
public import ChaosF.Section6.Proofs.OffsetDensity
public import ChaosF.Section6.Proofs.FrozenMeanCoarseGate
public import ChaosF.Section6.Proofs.RestoreOffsets
public import ChaosF.Section6.Proofs.XvalMeas
public import ChaosF.Section6.Proofs.FrozenMeanRaw
public import ChaosF.Section6.Proofs.FrozenMeanPartner
public import ChaosF.Section6.Proofs.FrozenWork

/-! The mean over the offset of the left particle, with the marker and the multiplier. -/

@[expose] public section

namespace ChaosF.S7

open Set Metric MeasureTheory ChaosF.Proofs S6
open CoulombCutoff (Pos)
open scoped ContDiff NNReal RealInnerProductSpace

attribute [local irreducible] gz scRf scTau scRho scBf scUv scYv scYf logScale in
set_option maxHeartbeats 800000 in
theorem mkr_cond (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ)
    (hCf : 0 ≤ Cf) (hpad : 0 < pad) :
    ∃ K : ℝ, 0 < K ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), IsMatching M → ∀ e : Fin n, (M e).1 ∈ S → (M e).2 ∈ S →
        (M e).1 ≠ (M e).2 → scBf N / 2 ≤ ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖ →
      ∀ (ξ : Fin N → Pos) (Q : Finset (Fin n)) (om : Fin n → Pos × Pos) (y : Pos), ∀ t ∈ Icc s F.θ,
      ∀ (E : ℝ → ℝ), (∀ u, E u ∈ Icc (0:ℝ) 1) → ∀ H : ℝ, 0 ≤ H → (∀ u ∈ Icc F.α F.θ, E u ≠ 0 → |u - s| ≤ H) →
        |∫ x, (F.mult s (frozenArray Zh M ξ Q om e (x,y)) (M e).1 (M e).2 *
              F.mark s (frozenArray Zh M ξ Q om e (x,y)) E (M e).1 (M e).2) *
            frozenMeanIntegrand (F := F) s Zh M ξ Q om e ((x,y),t) ∂(F.offLaw N s (Zh (M e).1))| ≤
          (if ‖(F.rel s Zh (M e).1 (M e).2 t).1‖ ≤ (A+1) * scRf N
            then min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖ else 0) *
          (K * logScale N ^ m' * scRho N * scRf N ^ (-(3:ℝ)) *
            ((scRho N / scRf N) ^ 8 + scRf N + scRf N / scBf N + H ^ 2)) := by
  classical
  obtain ⟨HX, hHX, hXE⟩ := frozen_concrete_reference_field_jets T pad Cf cf hpad hCf
  obtain ⟨D, hD, Nd, hDens⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨K₀, K₁, hK₀, hK₁, hamp⟩ := mkr_amp P hP Cf hCf
  obtain ⟨Lω, hLω⟩ := frozen_speed_switch_lip P hP
  obtain ⟨Lφ, hLφ⟩ := mkr_radial_lip hP.φ
  obtain ⟨Jb, hJb, hjb⟩ := frozen_uniform_jet_on_compact P.ψ (closedBall (0:Pos) 3)
    (isCompact_closedBall _ _) ((⊤ : ENat) : WithTop ENat) 8 (by simp) (fun x _ => hP.ψ.smooth.contDiffAt)
  set J : ℝ := 2 + |Jb| + ∑ k ∈ Finset.range 10, frozenJetConst Bs k with hJd
  have hjc : ∀ k, 0 ≤ frozenJetConst Bs k := fun k => by unfold frozenJetConst; positivity
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range 10, frozenJetConst Bs k := Finset.sum_nonneg fun k _ => hjc k
  have hJ : 2 ≤ J := by linarith only [hJd, hsum0, abs_nonneg Jb]
  have hJ1 : Jb ≤ J := by linarith only [hJd, hsum0, le_abs_self Jb]
  have hJ' : ∀ k : ℕ, 2 ≤ k → k ≤ 9 → frozenJetConst Bs k ≤ J := by
    intro k _ hk
    have hh := Finset.single_le_sum (s := Finset.range 10) (fun k _ => hjc k) (Finset.mem_range.mpr (by omega : k < 10))
    linarith only [hh, hJd, abs_nonneg Jb]
  clear_value J
  obtain ⟨Kf, hKf, hforce⟩ := mkr_force J hJ
  set B₀ := max 0 (Bs 0) with hB₀
  set CA := 500 * max 0 (Bs 1) + 168 * (Lφ : ℝ) * B₀ with hCA
  have hCA0 : 0 ≤ CA := by positivity
  set Kden := 15625000 + 2000 * B₀ + 250000 * CA with hKden
  have hKden0 : 0 ≤ Kden := by positivity
  set c₁ := frozenJetConst Bs 1 with hc₁
  have hc₁0 : 0 ≤ c₁ := hjc 1
  set Kg := Kden + 125000 * (32 * c₁ + 32) with hKg
  have hKg0 : 0 ≤ Kg := by positivity
  obtain ⟨Ng, hgate⟩ := signed_incr_gate_scales Cf C Kg m
  set H₀ := frozenErrorConst Bs HX with hH₀d
  have hH₀ : 0 ≤ H₀ := by unfold H₀ frozenErrorConst; positivity
  set c₀ := min (min (1 / (128 * (1 + Cf))) (min 1 (pad / 2))) (1 / (16 * (H₀ + 1) * (D + 1))) with hc₀
  have hc₀0 : 0 < c₀ := by
    refine lt_min (lt_min (by positivity) (lt_min one_pos (by positivity))) (by positivity)
  obtain ⟨Ns, hsc⟩ := mkr_scales Cf K₀ c₀ hCf hK₀ hc₀0
  obtain ⟨Nc, hcap⟩ := cap_scales Cf
  obtain ⟨Ne, hsm8⟩ := nc_small_scales Cf
  set m₀ := 4 * Real.pi * (2 + B₀) with hm₀
  have hm₀0 : 0 ≤ m₀ := by positivity
  set Ja := 256 * J * K₁ with hJa
  have hJa0 : 0 ≤ Ja := mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hJ])) (by linarith only [hK₁])
  set Q := Ja * (2 * Cf * (1 + H₀)) + 3 * Cf * (D + K₁) + (8 * Cf + 8 * (Lω : ℝ) * Cf) with hQ
  have hQ0 : 0 ≤ Q := by
    have h1 : 0 ≤ K₁ := by linarith only [hK₁]
    positivity
  set Kfin := m₀ * Kf * (Q + 1) * (|C| ^ 80 + 1) with hKfin
  have hKfin0 : 0 ≤ Kfin := by positivity
  refine ⟨Kfin + 1, by linarith only [hKfin0], m * 80, max Nd (max Ng (max Ns (max Nc Ne))), ?_⟩
  intro F N s hN h Zh S hS n M hM e hi hj hij hfast ξ Q' om y t ht E hE H hH hwin
  simp only [max_le_iff] at hN
  obtain ⟨hNd, hNg, hNs, hNc, hNe⟩ := hN
  have hN2 : 2 ≤ N := h.two
  obtain ⟨hs, hτ, hf, hy', hu, hVU, hτc, hRc, hb1⟩ := hsc N hNs hN2
  obtain ⟨he, hρ, hr, _, hbf, heρ, hrho, hvel₀, _⟩ := hcap N hNc F.E.β h.env.beta
  obtain ⟨hexp, hsmall8⟩ := hsm8 N hNe
  set i := (M e).1 with hid
  set j := (M e).2 with hjd
  set R := scRf N with hRd
  set ρ := scRho N with hρd
  set b := scBf N with hbd
  set Λ := C * logScale N ^ m with hΛd
  have hΛ : 1 ≤ Λ := by
    have h1 := hS.comp i hi
    have h2 : 1 ≤ (F.ccomp s Zh A i).card := by
      refine Finset.card_pos.mpr ⟨i, ?_⟩
      unfold Pred.ccomp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
    exact le_trans (by exact_mod_cast h2) h1
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  clear_value Λ
  have hτ1 : scTau N ≤ 1 := hs.τ1
  have hτsmall : scTau N ≤ 1 / (128 * (1 + Cf)) := hτc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτp : scTau N ≤ min 1 (pad / 2) := hτc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hRsmall : R ≤ 1 / (16 * (H₀ + 1) * (D + 1)) := hRc.trans (min_le_right _ _)
  have hR16 : R * (16 * (H₀ + 1) * (D + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hRsmall
  have hRH : H₀ * R ≤ 1 / 16 := by
    have h1 : 0 ≤ R * H₀ * D := mul_nonneg (mul_nonneg hr.le hH₀) hD.le
    have h2 : 0 ≤ R * D := mul_nonneg hr.le hD.le
    linarith only [hR16, h1, h2, hr]
  have hRD : D * R ≤ 1 / 2 := by
    have h1 : 0 ≤ R * H₀ * D := mul_nonneg (mul_nonneg hr.le hH₀) hD.le
    have h2 : 0 ≤ R * H₀ := mul_nonneg hr.le hH₀
    linarith only [hR16, h1, h2, hr]
  have hvel : 2 * Cf * scTau N ≤ b / 2 := by
    have : 0 ≤ 2 * (R / scTau N) := mul_nonneg (by norm_num) (div_nonneg hr.le hτ.le)
    linarith only [hvel₀, this]
  have hPF : F.P.Ok := h.prof.symm ▸ hP
  have hLF : LipschitzWith Lω F.P.ω := h.prof.symm ▸ hLω
  have hLφF : LipschitzWith Lφ F.P.φ := h.prof.symm ▸ hLφ
  have hgz1 : 1 ≤ gz 1 N := by
    unfold gz
    exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hgzm : gz (-1) N ≤ 1 := by
    unfold gz
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hgz2 : 0 < gz 2 N := by
    unfold gz
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hgz3 : 0 ≤ gz (-3) N := by
    unfold gz
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hg := hgate N hNg hN2
  rw [← hΛd] at hg
  obtain ⟨hden, hsmallB⟩ := mkr_gate_small (N := N) Cf Λ Kden c₁ hCf hΛ0 hKden0 hc₁0 hgz1 hgz2 hgz3 hτ hτ1 hτsmall
    (hKg ▸ hg)
  -- the configurations
  set X : Pos → Config N := fun x => frozenArray Zh M ξ Q' om e (x,y) with hXd
  set ξf : Pos → Fin N → Pos := fun x => freeze M Q' e (glue M ξ (Function.update om e (x,y))) with hξf
  have hXs : ∀ x, X x = shift Zh (ξf x) := fun x => rfl
  have hunit : ∀ x l, ‖ξf x l‖ ≤ 1 := fun x => frozen_array_unit M ξ Q' om e (x,y)
  have hsT : s ∈ Icc 0 F.E.T := ⟨h.ok.start.trans h.mem.1, h.mem.2.trans h.ok.stop⟩
  have htT : t ∈ Icc 0 F.E.T := ⟨h.ok.start.trans (h.mem.1.trans ht.1), ht.2.trans h.ok.stop⟩
  set W : Pos → ℝ := fun x => F.mult s (X x) i j * F.mark s (X x) E i j with hWd
  have hrhs : 0 ≤ (if ‖(F.rel s Zh i j t).1‖ ≤ (A+1) * R
        then min 1 ‖(F.rel s Zh i j F.α).2‖ else 0) *
      ((Kfin + 1) * logScale N ^ (m * 80) * ρ * R ^ (-(3:ℝ)) * ((ρ / R) ^ 8 + R + R / b + H ^ 2)) := by
    have hlog : 0 ≤ logScale N := by unfold logScale RepulsiveChaos.logScale; exact Real.log_nonneg (by
      have : (2:ℝ) ≤ N := by exact_mod_cast hN2
      linarith only [this])
    have h1 : 0 ≤ R / b := div_nonneg hr.le hbf.le
    have h2 : 0 ≤ (ρ / R) ^ 8 := pow_nonneg (div_nonneg hρ.le hr.le) _
    have h3 : 0 ≤ R ^ (-(3:ℝ)) := Real.rpow_nonneg hr.le _
    refine mul_nonneg ?_ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hKfin0])
      (pow_nonneg hlog _)) hρ.le) h3) (add_nonneg (add_nonneg (add_nonneg h2 hr.le) h1) (sq_nonneg _)))
    split_ifs
    · exact le_min zero_le_one (norm_nonneg _)
    · exact le_rfl
  have hxD (x : Pos) : frozenMeanIntegrand (F := F) s Zh M ξ Q' om e ((x,y),t) =
      inner ℝ (fineK F.E F.Kt N (F.dz s (X x) i j t).1) (F.coef s (X x) i j t) :=
    frozen_mean_integrand_eq s Zh M ξ Q' om e (x,y) t P Bs T pad Cf cf h ht
  change |∫ x, W x * frozenMeanIntegrand (F := F) s Zh M ξ Q' om e ((x,y),t) ∂(F.offLaw N s (Zh i))| ≤ _
  have hzero : (∀ x, W x * frozenMeanIntegrand (F := F) s Zh M ξ Q' om e ((x,y),t) = 0) →
      |∫ x, W x * frozenMeanIntegrand (F := F) s Zh M ξ Q' om e ((x,y),t) ∂(F.offLaw N s (Zh i))| ≤
        (if ‖(F.rel s Zh i j t).1‖ ≤ (A+1) * R then min 1 ‖(F.rel s Zh i j F.α).2‖ else 0) *
          ((Kfin + 1) * logScale N ^ (m * 80) * ρ * R ^ (-(3:ℝ)) * ((ρ / R) ^ 8 + R + R / b + H ^ 2)) := by
    intro hz
    rw [integral_congr_ae (ae_of_all _ hz), integral_zero, abs_zero]
    exact hrhs
  by_cases hex : ∃ ζ : Fin N → Pos, (∀ l, ‖ζ l‖ ≤ 1) ∧ 0 < F.mult s (shift Zh ζ) i j
  swap
  · refine hzero fun x => ?_
    have h0 : F.mult s (X x) i j = 0 := by
      refine le_antisymm (not_lt.mp fun hp => hex ⟨ξf x, hunit x, hXs x ▸ hp⟩) ?_
      exact (mkr_mult_mem_aux (F := F) s (X x) hPF i j).1
    simp only [hWd, h0, zero_mul]
  obtain ⟨ζ, hζ, hmζ⟩ := hex
  -- the gate at the points where the multiplier does not vanish
  have hg1 : ∀ x, 0 < F.mult s (X x) i j → F.den s (X x) i j = 1 ∧ F.den s (X x) j i = 1 ∧
      ‖(F.corr s (X x) i j t).1‖ ≤ R ∧ ‖(F.corr s (X x) j i t).1‖ ≤ R := by
    intro x hm
    have hRg : R * gz (-1) N ≤ R := mul_le_of_le_one_right hr.le hgzm
    have h1 := signed_incr_gate_den (F := F) s Zh (ξf x) P Bs T pad Cf cf A Λ h hPF hLφF S hS i j hi hΛ0
      hexp (hunit x) hr hτ hf hy' hu hVU (hXs x ▸ hm) hden
    have h2 := signed_incr_gate_den (F := F) s Zh (ξf x) P Bs T pad Cf cf A Λ h hPF hLφF S hS j i hj hΛ0
      hexp (hunit x) hr hτ hf hy' hu hVU (by rw [← cap_mult_symm]; exact hXs x ▸ hm) hden
    exact ⟨h1.1, h2.1, ((h1.2 t ht).1).trans hRg, ((h2.2 t ht).1).trans hRg⟩
  have hWpos : ∀ x, W x ≠ 0 → 0 < F.mult s (X x) i j := by
    intro x hx
    refine lt_of_le_of_ne (mkr_mult_mem_aux (F := F) s (X x) hPF i j).1 fun h0 => hx ?_
    simp only [hWd, ← h0, zero_mul]
  by_cases h7 : ‖(F.rel s Zh i j t).1‖ ≤ 7 * R
  swap
  · refine hzero fun x => ?_
    by_cases hWx : W x = 0
    · rw [hWx, zero_mul]
    obtain ⟨g1, g2, g3, g4⟩ := hg1 x (hWpos x hWx)
    have hD0 := frozen_mean_coarse_gate s Zh (ξf x) (hunit x) i j t ht P Bs T pad Cf cf h hexp hr he heρ hrho
      g1 g2 g3 g4 7 le_rfl (lt_of_not_ge h7)
    rw [hxD]
    change fineK F.E F.Kt N (F.dz s (X x) i j t).1 = 0 at hD0
    rw [hD0, inner_zero_left, mul_zero]
  have hnear : ‖(F.rel s Zh i j t).1‖ ≤ (A+1) * R :=
    h7.trans (mul_le_mul_of_nonneg_right (by linarith only [hA]) hr.le)
  rw [if_pos hnear]
  set w := min 1 ‖(F.rel s Zh i j F.α).2‖ with hwd
  have hw : 0 ≤ w := le_min zero_le_one (norm_nonneg _)
  -- the amplitude and the unguarded map
  have hξ₀ : ∀ l, ‖ξf 0 l‖ ≤ 1 := hunit 0
  obtain ⟨Wt, hWs, hW01, hWj, hWe⟩ := hamp F N s Bs T pad cf h hs hτ hf hy' hu Zh (ξf 0) hξ₀ i j hij
    A Λ S hS hi hj hΛ hA ζ hζ hmζ E hE H hH hwin
  have hXupd : ∀ x : Pos, ‖x‖ ≤ 1 → X x = Function.update (shift Zh (ξf 0)) i ((Zh i).1 - R • x, (Zh i).2) := by
    intro x hx
    funext k
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self]
      have hkeep := (restore_receiver_not_mem M hM Q' e).1
      change shift Zh (freeze M Q' e (glue M ξ (Function.update om e (x,y)))) i = _
      simp only [hid, shift, freeze, if_neg hkeep, probe_glue_first M hM, Function.update_self, clip,
        if_pos hx, ← hRd]
    · rw [Function.update_of_ne hk]
      exact frozen_shift_update_congr_component Zh M ξ Q' om e (x,y) (0,y) k (Or.inr hk) (Or.inl rfl)
  set Zc : Pos → Pos := fun x => (F.path s (frozenRawArray Zh M ξ Q' om e x) i t +
    F.corr s (frozenRawArray Zh M ξ Q' om e x) i j t).1 with hZc
  set z : Pos := (F.pred s (frozenArray Zh M ξ Q' om e (0,y)) j i t).1 with hz
  set G := fineK F.E F.Kt N with hG
  have hDG : ∀ x : Pos, ‖x‖ ≤ 1 → W x ≠ 0 → G (F.dz s (X x) i j t).1 = G (Zc x - z) := fun x hx hWx =>
    congrArg G (mkr_dz_raw s Zh M hM ξ Q' om e hij x y hx t (hg1 x (hWpos x hWx)).1)
  -- the map certificate
  have hX (u : ℝ) (hu' : u ∈ Icc s F.θ) := hXE h hτp (Zh i) u hu'
  have hmap := signed_incr_actual_map_of_gate (F := F) s t Zh M ξ Q' om e P Bs T pad Cf cf h ht hr hτ.le hτ1
    hexp HX J (by linarith only [hHX]) hJ hJ' (fun u hu' => ⟨(hX u hu').1, (hX u hu').2.2.1⟩)
    (fun u hu' => ⟨(hX u hu').2.1, (hX u hu').2.2.2⟩) (hRH.trans le_rfl) hPF A Λ S hS hi ζ hζ hmζ hτ
    hf hy' hu hsmallB
  obtain ⟨Wm, hφd, hχ, hφn, hχn, hclose, hclose', hχj⟩ := hmap
  change ∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ (frozenNormalize R Zc) x at hφd
  change ∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ (frozenNormalize R Zc) x - ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8 at hφn
  change ∀ x ∈ ball (0:Pos) 3, dist (frozenNormalize R Zc x) (frozenNormalize R Wm x) ≤ H₀ * R at hclose
  change ∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ (frozenNormalize R Zc) x - fderiv ℝ (frozenNormalize R Wm) x‖ ≤ H₀ * R at hclose'
  -- the bump times the amplitude
  set ψ := P.ψ with hψd
  set bb : Pos → ℝ := fun x => ψ x * Wt x with hbb
  have hψs : ContDiff ℝ ∞ ψ := hP.ψ.smooth
  have hψ0 : ∀ x, 0 ≤ ψ x := hP.ψ.nonneg
  have hψsupp : ∀ x : Pos, 1 < ‖x‖ → ψ x = 0 := fun x hx => hP.ψ.support x hx
  have hψJ : ∀ x, ψ x ≤ J := by
    intro x
    by_cases hx : ‖x‖ ≤ 1
    · have hh := hjb x (by rw [mem_closedBall, dist_zero_right]; linarith only [hx]) 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hψ0 x)] at hh
      exact hh.trans hJ1
    · rw [hψsupp x (lt_of_not_ge hx)]; linarith only [hJ]
  set Λa := Ja * Λ ^ 80 with hΛa
  have hK₁0 : 0 < K₁ := by linarith only [hK₁]
  have hΛ80 : 1 ≤ Λ ^ 80 := one_le_pow₀ hΛ
  have hΛapos : 0 < Λa := mul_pos (mul_pos (mul_pos (by norm_num) (by linarith only [hJ])) hK₁0)
    (lt_of_lt_of_le one_pos hΛ80)
  have hbbs : ContDiff ℝ ∞ bb := hψs.mul hWs
  have hbbj : ∀ x ∈ ball (0:Pos) 3, ∀ k ≤ 8, ‖iteratedFDeriv ℝ k bb x‖ ≤ Λa := by
    intro x hx k hk
    have hx3 : ‖x‖ < 3 := by simpa [mem_ball, dist_zero_right] using hx
    have h1 := mkr_bump_jets ψ Wt hψs hWs x J (K₁ * Λ ^ 80)
      (fun k hk => (hjb x (ball_subset_closedBall hx) k hk).trans hJ1) (hWj x hx3) k hk
    exact h1.trans (le_of_eq (by rw [hΛa, hJa]; ring))
  have hfo := hforce (F := F) (N := N) (Bs := Bs) Zc Wm bb ψ (H₀ * R) Λa z (mul_nonneg hH₀ hr.le)
    h.env.cut he heρ h.ok.smoothed hr hΛapos hφd hχ hφn hχn hclose hclose' hχj hbbs
    (fun x hx => by simp only [hbb, hψsupp x hx, zero_mul]) hbbj hψ0 hψJ hψsupp
  set L := (4 * Real.pi * (2 + max 0 (Bs 0))) * scRho N * Kf * scRf N ^ (-(3:ℝ)) with hLd
  -- measurability
  have hcont : ContinuousOn Zc (closedBall (0:Pos) 1) := by
    intro x hx
    have hx3 : x ∈ ball (0:Pos) 3 := closedBall_subset_ball (by norm_num) hx
    have h1 : ContinuousAt (frozenNormalize R Zc) x := (hφd x hx3).continuousAt
    have h2 : Zc = fun x => Zc 0 + (-R) • frozenNormalize R Zc x :=
      funext fun x => frozen_normalize_unnormalize R hr.ne' Zc x
    rw [h2]
    exact (continuousAt_const.add (h1.const_smul (-R))).continuousWithinAt
  set D1 : Pos → Pos := (closedBall (0:Pos) 1).indicator (fun x => G (Zc x - z)) with hD1
  have hGm : Measurable G := ((pi_core_continuous h.env.cut he).sub h.ok.smoothed.smooth.continuous).measurable
  have hD1m : Measurable D1 := mkr_indicator_meas G Zc z hGm hcont
  set Sx : Pos → Pos := fun x => F.coef s (X x) i j t with hSx
  have hSm : Measurable Sx := by
    have hh := (frozen_score_ext_meas s i j P Bs T pad Cf cf h hPF).comp
      (((frozen_array_measurable Zh M ξ Q' om e).comp (measurable_id.prodMk (measurable_const (a := y)))).prodMk
        (measurable_const (a := t)))
    convert hh using 1
    funext x
    exact (frozen_score_ext_eq s i j (X x, t) htT).symm
  set p := F.offDens N s (Zh i) with hp
  have hswin : s ∈ paddedWindow F.E.T pad :=
    ⟨by linarith only [h.env.data.pad_pos, h.ok.start, h.mem.1], by linarith only [h.env.data.pad_pos, h.ok.stop, h.mem.2]⟩
  have hwindow : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := fun u hu' =>
    ⟨by linarith only [h.env.data.pad_pos, h.ok.start, hu'.1], by linarith only [h.env.data.pad_pos, h.ok.stop, hu'.2]⟩
  have hDens' := hDens F N s hNd h
  have hpcont : Continuous p := by
    unfold p Pred.offDens
    exact (hPF.ψ.smooth.continuous.mul (od_shift_cont (od_slice_cont h.env.data hswin) (scRf N) (Zh i))).div_const _
  have hpn (x : Pos) : 0 ≤ p x := by
    unfold p Pred.offDens
    exact div_nonneg (mul_nonneg (hPF.ψ.nonneg _) (h.env.data.positive s hswin _).le)
      (hDens'.2.2.2 (Zh i)).1.le
  have hpb (x : Pos) : |p x - ψ x| ≤ D * R * ψ x := by
    have := (hDens'.2.2.2 (Zh i)).2.2.2 x
    rw [← hRd] at this
    exact this
  have hWm : Measurable W := by
    have h1 : Measurable X := (frozen_array_measurable Zh M ξ Q' om e).comp (measurable_id.prodMk measurable_const)
    exact ((xv_mult_meas s i j P Bs T pad Cf cf h hPF).comp h1).mul
      ((marker_measurable F h.env hPF hswin hwindow E hE i j).comp h1)
  have hW01' : ∀ x, 0 ≤ W x ∧ W x ≤ 1 := fun x =>
    mul_unit_bounds (mkr_mult_mem_aux (F := F) s (X x) hPF i j) (mkr_mark_mem_aux (F := F) s (X x) hPF E hE i j)
  -- the one sided comparison
  set Err := D * R + K₁ * Λ ^ 2 * (R + H ^ 2) with hErr
  have hRH0 : 0 ≤ R + H ^ 2 := add_nonneg hr.le (sq_nonneg _)
  have hErr0 : 0 ≤ Err := add_nonneg (mul_nonneg hD.le hr.le)
    (mul_nonneg (mul_nonneg hK₁0.le (sq_nonneg _)) hRH0)
  have hAb : ∀ x, |p x * W x - bb x| ≤ Err * ψ x :=
    mkr_amp_compare p W Wt ψ (D * R) (K₁ * Λ ^ 2 * (R + H ^ 2)) (mul_nonneg hD.le hr.le) hW01' hψ0 hψsupp hpb
      fun x hx => by
        have := hWe x hx
        simp only [← hRd, ← hXupd x hx] at this
        exact this
  have hbb0 : ∀ x, 0 ≤ bb x := fun x => mul_nonneg (hψ0 x) (hW01 x).1
  have hbbψ : ∀ x, bb x ≤ ψ x := fun x => mul_le_of_le_one_right (hψ0 x) (hW01 x).2
  have hmem : ∀ x : Pos, ‖x‖ ≤ 1 → x ∈ closedBall (0:Pos) 1 := fun x hx => by
    rwa [mem_closedBall, dist_zero_right]
  have hsign : ‖∫ x, bb x • D1 x‖ ≤ Λa * L * ((scRho N / scRf N) ^ 8 + H₀ * R) := by
    have h1 : (fun x => bb x • D1 x) = fun x => bb x • G (Zc x - z) := by
      funext x
      by_cases hx : ‖x‖ ≤ 1
      · rw [hD1, indicator_of_mem (hmem x hx)]
      · simp only [hbb, hψsupp x (lt_of_not_ge hx), zero_mul, zero_smul]
    rw [h1]
    exact hfo.1
  have habsI : (fun x => ψ x * ‖D1 x‖) = fun x => ψ x * ‖G (Zc x - z)‖ := by
    funext x
    by_cases hx : ‖x‖ ≤ 1
    · rw [hD1, indicator_of_mem (hmem x hx)]
    · rw [hψsupp x (lt_of_not_ge hx), zero_mul, zero_mul]
  have hψi : Integrable ψ := by
    refine hψs.continuous.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0:Pos) 1) fun x hx => hψsupp x ?_
    simpa [mem_closedBall, dist_zero_right] using hx
  set cap := (2 + max 0 (Bs 0)) * (F.E.ε N ^ 2)⁻¹ with hcapd
  have hcap0 : 0 ≤ cap := by positivity
  have hcapG : ∀ v, ‖G v‖ ≤ cap := by
    intro v
    refine (frozen_fine_norm F Bs h.env.cut h.ok.smoothed he (by rw [← hρd]; exact heρ) v).trans ?_
    split_ifs
    · refine mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos he _) ?_) (by positivity)
      exact pow_le_pow_left₀ he.le (le_max_left _ _) _
    · rw [mul_zero]; exact hcap0
  have hD1c : ∀ x, ‖D1 x‖ ≤ cap := by
    intro x
    rw [hD1, norm_indicator_eq_indicator_norm]
    exact indicator_le' (fun _ _ => hcapG _) (fun _ _ => hcap0) x
  have hI : Integrable (fun x => ψ x * ‖D1 x‖) := by
    refine (hψi.mul_const cap).mono' (hψs.continuous.measurable.mul hD1m.norm).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hψ0 x) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hD1c x) (hψ0 x)
  have hsc := fun x : Pos => frozen_mean_concrete_score s Zh (ξf x) (hunit x) i j t ht P Bs T pad Cf cf h hPF
    Lω hLF hexp hr hbf hb1 (by rw [← hRd, ← hbd]; exact hsmall8) hvel hfast h7
  have hone := mkr_one_side (fun x => p x * W x) bb ψ D1 Sx (F.coef s Zh i j t) Err (3 * Cf * w)
    ((8 * Cf + 8 * (Lω : ℝ) * Cf) * (R / b) * w) (Λa * L * ((scRho N / scRf N) ^ 8 + H₀ * R)) L
    hErr0 (mul_nonneg (mul_nonneg (by norm_num) hCf) hw)
    (mul_nonneg (mul_nonneg (by positivity) (div_nonneg hr.le hbf.le)) hw) hψ0
    (hpcont.measurable.mul hWm) hbbs.continuous.measurable hD1m hSm hbb0 hbbψ hAb
    (fun x => (hsc x).2.1) (fun x => (hsc x).2.2) hI (by rw [habsI]; exact hfo.2) hsign
  have heq : (∫ x, W x * frozenMeanIntegrand (F := F) s Zh M ξ Q' om e ((x,y),t) ∂(F.offLaw N s (Zh i))) =
      ∫ x, (p x * W x) * inner ℝ (D1 x) (Sx x) := by
    unfold Pred.offLaw
    rw [integral_withDensity_eq_integral_toReal_smul hpcont.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1
    funext x
    change (ENNReal.ofReal (p x)).toReal • (W x * _) = _
    rw [ENNReal.toReal_ofReal (hpn x), smul_eq_mul, hxD, ← mul_assoc]
    by_cases hx : ‖x‖ ≤ 1
    · by_cases hWx : W x = 0
      · rw [hWx, mul_zero, zero_mul, zero_mul]
      rw [hD1, indicator_of_mem (hmem x hx), ← hDG x hx hWx]
    · have hp0 : p x = 0 := by
        have := hpb x
        rw [hψsupp x (lt_of_not_ge hx), mul_zero, sub_zero] at this
        exact abs_nonpos_iff.mp this
      rw [hp0, zero_mul, zero_mul, zero_mul]
  rw [heq]
  refine hone.trans ?_
  -- the constants
  have hS₀ : ‖F.coef s Zh i j t‖ ≤ 2 * Cf * w := (hsc 0).1
  have hρR : 0 ≤ (scRho N / scRf N) ^ 8 := by rw [← hρd, ← hRd]; exact pow_nonneg (div_nonneg hρ.le hr.le) _
  have hRb : 0 ≤ R / b := div_nonneg hr.le hbf.le
  have hL0 : 0 ≤ L := by
    have h1 : 0 ≤ R ^ (-(3:ℝ)) := Real.rpow_nonneg hr.le _
    have h2 : L = m₀ * ρ * Kf * R ^ (-(3:ℝ)) := by rw [hLd, hm₀, hB₀]
    rw [h2]
    exact mul_nonneg (mul_nonneg (mul_nonneg hm₀0 hρ.le) hKf.le) h1
  rw [← hρd, ← hRd] at hρR ⊢
  set Sm := (ρ / R) ^ 8 + R + R / b + H ^ 2 with hSmd
  have hSm0 : 0 ≤ Sm := add_nonneg (add_nonneg (add_nonneg hρR hr.le) hRb) (sq_nonneg _)
  have htot := mkr_arith (Λ := Λ) (K₁ := K₁) (D := D) (H₀ := H₀) (Cf := Cf) (Lω := (Lω : ℝ)) (J := J)
    (R := R) (b := b) (H := H) (w := w) (L := L) (P := (ρ / R) ^ 8) (s0 := ‖F.coef s Zh i j t‖)
    hΛ hK₁0.le hD.le hH₀ hCf (NNReal.coe_nonneg _) (by linarith only [hJ]) hr.le hRb hρR hw hL0 hS₀
  rw [← hJa, ← hQ, ← hΛa, ← hErr, ← hSmd] at htot
  refine htot.trans ?_
  have hlog : 0 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    refine Real.log_nonneg ?_
    have : (2:ℝ) ≤ N := by exact_mod_cast hN2
    linarith only [this]
  have hΛlog : Λ ^ 80 ≤ (|C| ^ 80 + 1) * logScale N ^ (m * 80) := by
    have h1 : Λ ^ 80 = |C| ^ 80 * logScale N ^ (m * 80) := by
      rw [hΛd, mul_pow, ← pow_mul, ← abs_pow, abs_of_nonneg (Even.pow_nonneg (by decide) C)]
    rw [h1]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hlog _)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hw
  have h2 : L = m₀ * ρ * Kf * R ^ (-(3:ℝ)) := by rw [hLd, hm₀, hB₀]
  have h3 : 0 ≤ R ^ (-(3:ℝ)) := Real.rpow_nonneg hr.le _
  have h4 : Λ ^ 80 * Q ≤ (|C| ^ 80 + 1) * logScale N ^ (m * 80) * (Q + 1) :=
    mul_le_mul hΛlog (le_add_of_nonneg_right zero_le_one) hQ0
      (mul_nonneg (by positivity) (pow_nonneg hlog _))
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hSm0) hL0
  refine h5.trans ?_
  have h6 : L * ((|C| ^ 80 + 1) * logScale N ^ (m * 80) * (Q + 1) * Sm) =
      Kfin * logScale N ^ (m * 80) * ρ * R ^ (-(3:ℝ)) * Sm := by
    rw [h2, hKfin]; ring
  rw [h6]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hlog _)) hρ.le) h3) hSm0

end ChaosF.S7
