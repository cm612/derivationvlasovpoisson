module
public import ChaosF.Section6.Proofs.FrozenMeanScales
public import ChaosF.Section6.Proofs.FrozenMeanTimeFinish
public import ChaosF.Section6.Proofs.FrozenMeanConditionalScore
public import ChaosF.Section6.Proofs.OffsetDensity

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory ChaosF.Proofs
open scoped NNReal ENNReal
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

set_option maxHeartbeats 750000 in
/-- Close the frozen conditional mean by the one-sided density method. -/
theorem frozen_mean_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ (ξ : Fin N → Pos) (C₁ : Finset (Fin n)), ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos,
        |∫ x, F.Xval s Zh (Icc t₁ t₂) M ξ C₁ (Function.update ω e x) e ∂(F.pairLaw s Zh M e)| ≤ C' * F.Jw s Zh (A + 1) (F.hor N) (M e).1 (M e).2 * ((scRho N / scRf N) ^ 8 + scRf N / scBf N) := by
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,1,fun F N s _ h => (hCf h.env.data.C_pos).elim⟩
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,one_pos,1,fun F N s _ h => (hpad h.env.data.pad_pos).elim⟩
  obtain ⟨H,hH,hXE⟩ := frozen_concrete_reference_field_jets T pad Cf cf hpad hCf.le
  obtain ⟨D,hD,Nd,hDens⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨Ng,hG⟩ := guards_proof P hP Bs T pad Cf cf A hA C m
  obtain ⟨Ns,hS⟩ := frozen_mean_scales pad Cf C D m Bs H hpad hCf.le hD.le (by linarith)
  obtain ⟨Nc,hC⟩ := cap_scales Cf
  obtain ⟨Ne,hE⟩ := nc_small_scales Cf
  obtain ⟨L,hL⟩ := frozen_speed_switch_lip P hP
  obtain ⟨Jb,hJb,hjb⟩ := frozen_uniform_jet_on_compact P.ψ (closedBall (0:Pos) 3)
    (isCompact_closedBall _ _) (∞ₛ) 8 (by simp) (fun x _ => hP.ψ.smooth.contDiffAt)
  let J : ℝ := 2+Jb+∑ k∈Finset.range 10,frozenJetConst Bs k
  have hJ : 2 ≤ J := by
    unfold J
    have hh := Finset.sum_nonneg (s:=Finset.range 10) (fun k _ => by unfold frozenJetConst; positivity : ∀ k∈Finset.range 10, 0 ≤ frozenJetConst Bs k)
    linarith
  have hJ1 : Jb ≤ J := by
    unfold J
    have hh := Finset.sum_nonneg (s:=Finset.range 10) (fun k _ => by unfold frozenJetConst; positivity : ∀ k∈Finset.range 10, 0 ≤ frozenJetConst Bs k)
    linarith
  have hJ' (k : ℕ) (_ : 2 ≤ k) (hk : k ≤ 9) : frozenJetConst Bs k ≤ J := by
    have hh := Finset.single_le_sum (s:=Finset.range 10)
      (fun k _ => by unfold frozenJetConst; positivity : ∀ k∈Finset.range 10, 0 ≤ frozenJetConst Bs k)
      (Finset.mem_range.mpr (by omega : k<10))
    unfold J
    linarith
  obtain ⟨K,hK,hCanc⟩ := frozen_conditional_force J hJ
  let m₀ := 4*Real.pi*(2+max 0 (Bs 0))
  let C₀ := 2*Cf+4*(3*Cf*D+8*Cf+8*(L:ℝ)*Cf)
  let H₀ := frozenErrorConst Bs H
  let C' := m₀*K*C₀*(1+H₀)
  have hH₀ : 0 ≤ H₀ := by unfold H₀ frozenErrorConst; positivity
  have hC' : 0<C' := by unfold C' m₀ C₀; positivity
  refine ⟨C',hC',max Nd (max Ng (max Ns (max Nc Ne))),?_⟩
  intro F N s hN h Zh S hCoarse n M hM t₁ t₂ h₁ h₂ h₃ ξ Q e heQ ω
  obtain ⟨he,hρ,hr,hτ,hf,heρ,hrho,hvel₀,hspace⟩ := hC N (by omega) F.E.β h.env.beta
  obtain ⟨hexp,hsmall⟩ := hE N (by omega)
  obtain ⟨hτp,hη,hε,hf₁,hRows⟩ := hS N (by omega) h.two
  have hτpad := hτp.trans (min_le_right _ _)
  have hτ1 := hτp.trans (min_le_left _ _)
  have hvel : 2*Cf*scTau N ≤ scBf N/2 := by nlinarith [show 0 ≤ scRf N/scTau N by positivity]
  let i := (M e).1
  let j := (M e).2
  let r := scRf N
  let R := scRho N
  let B := m₀*R*K*r^(-(3:ℝ))
  let η := H₀*r
  let B' := B*C₀*((R/r)^8+η+r/scBf N)
  have hR : 0<R := hρ
  have hr' : 0<r := hr
  have hB : 0 ≤ B := by unfold B m₀; positivity
  have hB' : 0 ≤ B' := by unfold B' C₀ η; positivity
  have hη' : 0 ≤ η := by unfold η; positivity
  have hPF : F.P.Ok := h.prof.symm ▸ hP
  have hLF : LipschitzWith L F.P.ω := h.prof.symm ▸ hL
  have hrow := hRows _ (guard_selected_rows s Zh h.two A (C*logScale N^m) S hCoarse
    i j (hM.mem e).1 (hM.selected e)).1
  have hfast := (hM.cand e).2.1
  have hij := (hM.cand e).1
  have hguard (x : Pos×Pos) := hG F N s (by omega) h Zh S hCoarse i (hM.mem e).1
    j (hM.mem e).2 hij (hM.selected e) _ (frozen_array_unit M ξ Q ω e x)
  have hguard' (x : Pos×Pos) := hG F N s (by omega) h Zh S hCoarse j (hM.mem e).2
    i (hM.mem e).1 hij.symm (fun k hjk hik => ((hM.selected e) k hik hjk).symm) _
      (frozen_array_unit M ξ Q ω e x)
  have hgz : gz (-1) N ≤ 1 := by
    unfold gz
    rw [←Real.rpow_zero (N:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  let b := P.ψ
  let p := F.offDens N s (Zh i)
  have hswin : s∈paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.mem.2]⟩
  have hDens' := hDens F N s (by omega) h
  haveI : IsProbabilityMeasure (F.offLaw N s (Zh i)) := hDens'.2.1 _
  haveI : IsProbabilityMeasure (F.offLaw N s (Zh j)) := hDens'.2.1 _
  have hpcont : Continuous p := by
    unfold p Pred.offDens
    exact (hPF.ψ.smooth.continuous.mul (od_shift_cont (od_slice_cont h.env.data hswin) r (Zh i))).div_const _
  have hpn (x : Pos) : 0 ≤ p x := by
    unfold p Pred.offDens
    exact div_nonneg (mul_nonneg (hPF.ψ.nonneg _) (h.env.data.positive s hswin _).le)
      (hDens'.2.2.2 (Zh i)).1.le
  have hbi : Integrable b := by
    apply hP.ψ.smooth.continuous.integrable_of_hasCompactSupport
    refine HasCompactSupport.intro (isCompact_closedBall (0:Pos) 1) ?_
    intro x hx
    exact hP.ψ.support x (by simpa [Metric.mem_closedBall,dist_zero_right] using hx)
  have hpb (x : Pos) : |p x-b x| ≤ D*r*b x := (hDens'.2.2.2 (Zh i)).2.2.2 x
  have hBumpJets (x : Pos) (hx : x∈ball (0:Pos) 3) (k : ℕ) (hk : k ≤ 8) :
      ‖iteratedFDeriv ℝ k b x‖ ≤ J := (hjb x (ball_subset_closedBall hx) k hk).trans hJ1
  have hcond (t : ℝ) (ht : t∈Icc t₁ t₂) (y : Pos) :
      |∫ x, frozenMeanIntegrand (F:=F) s Zh M ξ Q ω e ((x,y),t) ∂(F.offLaw N s (Zh i))| ≤ 
      B'*(if ‖(F.rel s Zh i j t).1‖ ≤ (A+1)*r then min 1 ‖(F.rel s Zh i j F.α).2‖ else 0) := by
    have htt : t∈Icc s F.θ := ⟨h₁.trans ht.1,ht.2.trans h₃⟩
    have hX (u : ℝ) (hu : u∈Icc s F.θ) := hXE h hτp (Zh i) u hu
    have hmap := frozen_actual_map_bounds s t Zh M ξ Q ω e P Bs T pad Cf cf h htt hr hτ.le hτ1
      hexp H J (by linarith) hJ hJ' (fun u hu => ⟨(hX u hu).1,(hX u hu).2.2.1⟩)
      (fun u hu => ⟨(hX u hu).2.1,(hX u hu).2.2.2⟩) hη hrow
    have hforce := hCanc s t Zh M hM.matching ξ Q ω e y b η hη' h.env.cut he heρ h.ok.smoothed hr
      hP.ψ.smooth.contDiffOn hP.ψ.nonneg hP.ψ.support hBumpJets
      (fun x _ => (hguard (x,0)).1) hmap
    have hsc := frozen_mean_conditional_score s t Zh M ξ Q ω e y P T pad Cf cf h hPF htt
      hexp he heρ hrho hr hf hf₁ hsmall hvel p b hpcont.measurable hP.ψ.smooth.continuous.measurable
      hbi hpn hP.ψ.nonneg D η B hD.le hη' hB hε hpb L hLF (A+1) (by linarith) hfast
      (fun x => ⟨(hguard x).1,(hguard' x).1,
        ((hguard x).2.2 t htt).1.trans ((mul_le_mul_of_nonneg_left hgz hr.le).trans_eq (mul_one _)),
        ((hguard' x).2.2 t htt).1.trans ((mul_le_mul_of_nonneg_left hgz hr.le).trans_eq (mul_one _))⟩) hforce
    exact hsc.trans_eq (by unfold B'; ring)
  have htBound := frozen_mean_time_finish s t₁ t₂ Zh M ξ Q ω e P T pad Cf cf h hPF h₁ h₂ h₃ hτpad
    he heρ hr (fun x => (hguard x).2.1) (A+1) B' hB' hcond
  have hJw : 0 ≤ F.Jw s Zh (A+1) (F.hor N) i j := by
    unfold Pred.Jw
    apply mul_nonneg (by unfold charge; positivity)
    apply integral_nonneg_of_ae
    refine ae_of_all _ fun u => ?_
    change 0 ≤ if ‖(F.rel s Zh i j u).1‖ ≤ (A+1)*scRf N
      then min 1 ‖(F.rel s Zh i j F.α).2‖ else 0
    split_ifs <;> positivity
  have hRpow : r^(-(3:ℝ))=(r^3)⁻¹ := by rw [Real.rpow_neg hr.le]; norm_num <;> rfl
  have heq : B'*r^3/R = m₀*K*C₀*((R/r)^8+η+r/scBf N) := by
    unfold B' B
    rw [hRpow]
    field_simp
  have hErr : (R/r)^8+η+r/scBf N ≤ (1+H₀)*((R/r)^8+r/scBf N) := by
    have hh : r ≤ r/scBf N := (le_div_iff₀ hf).mpr (mul_le_of_le_one_right hr.le hf₁)
    have hηB := mul_le_mul_of_nonneg_left hh hH₀
    unfold η
    nlinarith [mul_nonneg hH₀ (pow_nonneg (div_nonneg hρ.le hr.le) 8)]
  have hCoeff : B'*r^3/R ≤ C'*((R/r)^8+r/scBf N) := by
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hErr (by unfold m₀ C₀; positivity)).trans_eq (by unfold C'; ring)
  refine htBound.trans ((mul_le_mul_of_nonneg_right hCoeff hJw).trans_eq ?_)
  ring

end ChaosF.S6
