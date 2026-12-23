module
public import VPFPChaos.Stops.ExitRepulsive
public import VPFPChaos.Stops.Initial
public import VPFPChaos.Stops.TotalStatement

/-! Assembly of the six exit masses with the order of constants of T1. -/
@[expose] public section
namespace VPFPChaos.Stops

open VPFPChaos VPFPChaos.Hierarchy MeasureTheory Set Filter Topology Asymptotics
open scoped ENNReal NNReal

/-- The velocity-exit estimate, supplied by group V. -/
def ExitVStatement (I : Interaction) : Prop :=
  ∀ (l0 C0 α Mα Λ : ℝ), 0 < α → ∃ M1 : ℝ, ∀ M : ℝ, M1 ≤ M → ∀ T0 : ℝ≥0, ∃ C : ℝ, ∃ N0 : ℕ,
    ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ → D.l0 = l0 → D.C0 = C0 → D.M = M → D.T ≤ T0 → N0 ≤ D.N →
      D.exitMass (fun u z => BadV I.geom D.N D.M u.2 z) ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(5 : ℝ)))

/-- The row-sum exit estimate. -/
def ExitQStatement (I : Interaction) : Prop :=
  ∀ l0 C0 : ℝ, ∃ A1 : ℝ, ∀ M : ℝ, 1 ≤ M → ∀ T0 : ℝ≥0, ∃ C : ℝ, ∃ N0 : ℕ,
    ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.M = M → D.T ≤ T0 → A1 ≤ D.A → N0 ≤ D.N →
      D.exitMass (fun _ z => BadQ I.geom D.N D.A z) ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(5 : ℝ)))

/-- The matching exit estimate. -/
def ExitMStatement (I : Interaction) : Prop :=
  ∀ (l0 C0 α Mα Λ : ℝ), 0 < α → ∀ M : ℝ, 1 ≤ M → ∀ T0 : ℝ≥0, ∃ C : ℝ, ∃ N0 : ℕ,
    ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ → D.l0 = l0 → D.C0 = C0 → D.M = M → D.T ≤ T0 → N0 ≤ D.N →
      D.exitMass (fun _ z => BadM I.geom D.N z) ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(1 / 5 : ℝ)))

private theorem rates_le (I : Interaction) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 0 ≤ failureRate I N ∧
      (N:ℝ)^(-(1/4:ℝ)) ≤ failureRate I N ∧
      (N:ℝ)^(-(5:ℝ)) ≤ failureRate I N ∧
      (N:ℝ)^(-(1/5:ℝ)) ≤ failureRate I N := by
  have hAs := (isLittleO_log_rpow_rpow_atTop (s:=1/5) 1 (by norm_num)).bound
    (show (0:ℝ)<1 by norm_num)
  have hAs' := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hAs
  obtain ⟨n0,hn0⟩ := eventually_atTop.1 hAs'
  refine ⟨max n0 2,fun N hN => ?_⟩
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN' : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hn : (0:ℝ) < N := by linarith
  have hL := Real.log_pos hN'
  have h := hn0 N ((le_max_left _ _).trans hN)
  change ‖Real.log (N:ℝ) ^ (1:ℝ)‖ ≤ 1 * ‖(N:ℝ)^(1/5:ℝ)‖ at h
  rw [Real.rpow_one,Real.norm_of_nonneg hL.le,Real.norm_of_nonneg (Real.rpow_nonneg hn.le _),one_mul] at h
  have hq : (N:ℝ)^(-(1/5:ℝ)) ≤ failureRate I N := by
    unfold failureRate
    split_ifs
    · exact le_rfl
    · rw [Real.rpow_neg hn.le,one_div]
      simpa [one_div] using inv_anti₀ hL h
  exact ⟨(Real.rpow_nonneg hn.le _).trans hq,
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans hq,
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans hq,hq⟩

private theorem exit_R_of {I : Interaction} (ha : ExitRAttractiveStatement I)
    (l0 C0 M CA : ℝ) (hM : 1 ≤ M) (T0 : ℝ≥0) :
    ∃ C : ℝ, ∃ N0 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.CA = CA → D.M = M → D.T ≤ T0 →
      N0 ≤ D.N → D.exitMass (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) ≤ ENNReal.ofReal (C*failureRate I D.N) := by
  rcases I.ε_eq with hp|hm
  · obtain ⟨C,N0,h⟩ := exit_R_repulsive hp l0 C0 M hM T0
    refine ⟨C,N0,fun D hl hC _ hMD hT hN => ?_⟩
    simpa [failureRate,hp] using h D hl hC hMD hT hN
  · obtain ⟨C,h⟩ := ha hm l0 C0 CA T0
    obtain ⟨N0,hN0⟩ := h M hM
    refine ⟨C*Real.exp (4*M^2),N0,fun D hl hC hCA hMD hT hN => ?_⟩
    simpa [failureRate,hm,Lg,div_eq_mul_inv,show (-1:ℝ) ≠ 1 by norm_num] using hN0 D hl hC hCA hMD hT hN

private theorem ofReal_rate_bound (a r q : ℝ) (hq : 0 ≤ q) (hr : r ≤ q) (hr0 : 0 ≤ r) :
    ENNReal.ofReal (a*r) ≤ ENNReal.ofReal (max a 0 * q) := by
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (le_max_left _ _) hr0).trans
    (mul_le_mul_of_nonneg_left hr (le_max_right _ _)))

/-- Total exit probability, conditional only on the other four exit statements. -/
theorem exit_total_of {I : Interaction} (hV : ExitVStatement I) (hQ : ExitQStatement I)
    (hM : ExitMStatement I) (hR : ExitRAttractiveStatement I) : ExitTotalStatement I := by
  intro α Mα Λ hα
  obtain ⟨A0m,Cd,Nd,hd⟩ := initial_discard (I:=I) α Mα Λ hα
  refine ⟨A0m,fun l0 C0 => ?_⟩
  obtain ⟨M1,hv⟩ := hV l0 C0 α Mα Λ hα
  obtain ⟨A1,hq⟩ := hQ l0 C0
  refine ⟨max A0m A1,M1,fun M hM1 CA T0 Cs0 => ?_⟩
  have hM0 : 1 ≤ M := (le_max_right _ _).trans hM1
  obtain ⟨Cv,Nv,hv'⟩ := hv M ((le_max_left _ _).trans hM1) T0
  obtain ⟨Cq,Nq,hq'⟩ := hq M hM0 T0
  obtain ⟨Cm,Nm,hm'⟩ := hM l0 C0 α Mα Λ hα M hM0 T0
  obtain ⟨Cc,Nc,hc⟩ := exit_clock (I:=I) l0 C0 α Mα Λ hα T0 Cs0
  obtain ⟨Cr,Nr,hr⟩ := exit_R_of hR l0 C0 M CA hM0 T0
  obtain ⟨Nx,hx⟩ := rates_le I
  let C := max Cd 0 + max Cc 0 + (max Cr 0+max Cv 0+max Cq 0+max Cm 0)
  let N0 := max Nd (max Nc (max Nr (max Nv (max Nq (max Nm Nx)))))
  refine ⟨C,N0,fun D hα' hMα' hΛ hl hC hCA hMD hT hCs hA0 hA hN => ?_⟩
  have hNd : Nd ≤ D.N := by dsimp [N0] at hN; omega
  have hNc : Nc ≤ D.N := by dsimp [N0] at hN; omega
  have hNr : Nr ≤ D.N := by dsimp [N0] at hN; omega
  have hNv : Nv ≤ D.N := by dsimp [N0] at hN; omega
  have hNq : Nq ≤ D.N := by dsimp [N0] at hN; omega
  have hNm : Nm ≤ D.N := by dsimp [N0] at hN; omega
  have hNx : Nx ≤ D.N := by dsimp [N0] at hN; omega
  obtain ⟨hF,hpow4,hpow5,hpow⟩ := hx D.N hNx
  let P := failureRate I D.N
  have hp4 := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) D.N) (-(1/4:ℝ))
  have hp5 := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) D.N) (-(5:ℝ))
  have hp := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) D.N) (-(1/5:ℝ))
  have hd' := (hd D hα' hMα' hΛ hA0 hNd).trans (ofReal_rate_bound Cd _ _ hF hpow4 hp4)
  have hc' := (hc D hα' hMα' hΛ hl hC hT hCs hNc).trans (ofReal_rate_bound Cc _ _ hF hpow4 hp4)
  have hr' := (hr D hl hC hCA hMD hT hNr).trans (ofReal_rate_bound Cr _ _ hF le_rfl hF)
  have hv'' := (hv' D hα' hMα' hΛ hl hC hMD hT hNv).trans (ofReal_rate_bound Cv _ _ hF hpow5 hp5)
  have hq'' := (hq' D hl hC hMD hT ((le_max_right _ _).trans hA) hNq).trans (ofReal_rate_bound Cq _ _ hF hpow5 hp5)
  have hm'' := (hm' D hα' hMα' hΛ hl hC hMD hT hNm).trans (ofReal_rate_bound Cm _ _ hF hpow hp)
  calc
    _ ≤ D.discMass + D.clockMass + (D.exitMass (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) +
        D.exitMass (fun u z => BadV I.geom D.N D.M u.2 z) + D.exitMass (fun _ z => BadQ I.geom D.N D.A z) +
        D.exitMass (fun _ z => BadM I.geom D.N z)) := exit_decomposition D
    _ ≤ ENNReal.ofReal (max Cd 0*P) + ENNReal.ofReal (max Cc 0*P) +
      (ENNReal.ofReal (max Cr 0*P) + ENNReal.ofReal (max Cv 0*P) + ENNReal.ofReal (max Cq 0*P) +
        ENNReal.ofReal (max Cm 0*P)) := add_le_add (add_le_add hd' hc')
          (add_le_add (add_le_add (add_le_add hr' hv'') hq'') hm'')
    _ = _ := by
      have hP : 0 ≤ P := hF
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [C,P]
      ring

end VPFPChaos.Stops
