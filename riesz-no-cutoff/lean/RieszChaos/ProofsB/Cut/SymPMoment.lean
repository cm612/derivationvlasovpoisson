module
public import RieszChaos.ProofsB.Cut.SymShiftFixed
public import RieszChaos.ProofsB.Cut.SymRegDefs
public import RieszChaos.ProofsB.Cut.SymRegCenter
public import RieszChaos.ProofsB.Cut.MixJetPTailCutoff

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology Interval InnerProductSpace

open CoulombCutoff

def cut_sym_P_row (D : CutTrial) (R : ℕ → ℝ) (K : Set ℝ) (sc : ℝ → MidScales) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, ∀ s ∈ Icc 0 D.T,
    rowNorm (vlasovMeasure D.g s) (cut_sym_p D R N ((sc z).r N) ((sc z).h N) s) ≤
      ENNReal.ofReal (C*(N:ℝ)^η*(Real.sqrt ((sc z).h N)*((sc z).r N)^(sc z).d))

def cut_sym_P_sup (D : CutTrial) (R : ℕ → ℝ) (K : Set ℝ) (sc : ℝ → MidScales) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, ∀ s ∈ Icc 0 D.T,
    supNorm (cut_sym_p D R N ((sc z).r N) ((sc z).h N) s) ≤
      ENNReal.ofReal (C*(N:ℝ)^η*((sc z).r N)^(-1+(sc z).d))

set_option maxHeartbeats 650000 in
theorem cut_sym_P_moment (D : CutTrial)
    (R : ℕ → ℝ) (hsy : cut_sym_data D R) (hfix : cut_sym_fixed D R)
    {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    (hrow : cut_sym_P_row D R K sc) (hsup : cut_sym_P_sup D R K sc)
    (l : ℕ) (hl : 1 ≤ l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, ∀ s ∈ Icc 0 D.T,
      eLpNorm (fun X : Config N => mshPClamp D.T ((sc z).h N)
        (cut_sym_Q D R N ((sc z).r N)) D.flow.Φ s X)
        (ENNReal.ofReal (2*(l:ℝ))) (productLaw D.g s N) ≤
        ENNReal.ofReal (C*(N:ℝ)^(-hsc.delta/4)) := by
  let η := hsc.delta/8
  have hη : 0 < η := by dsimp [η]; positivity [hsc.delta_pos]
  obtain ⟨A,hA,HA⟩ := hrow η hη
  obtain ⟨B,hB,HB⟩ := hsup η hη
  obtain ⟨C,hC,HC⟩ := mic_graph_moment_pairKernel l hl
  obtain ⟨Q,hQ,HQ⟩ := hsc.h_little
  obtain ⟨U,hU,HU⟩ := hsc.inverse_moment_little
  have Hlim : Tendsto (fun N : ℕ => Q*(N:ℝ)^(-hsc.delta)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop hsc.delta_pos).comp tendsto_natCast_atTop_atTop))
  have Hsmall : ∀ᶠ N : ℕ in atTop, Q*(N:ℝ)^(-hsc.delta) ≤ 1 :=
    (Hlim.eventually (gt_mem_nhds (zero_lt_one))).mono (fun _ h => h.le)
  refine ⟨C*(A*Real.sqrt Q+B*U),by positivity,?_⟩
  filter_upwards [HA,HB,HQ,HU,Hsmall,hsc.r_le_h,hsc.positive_lengths,eventually_ge_atTop (2:ℕ)] with
    N ha hb hq hu hsmall hrh hp hN z hz s hs
  have hN₁ : 1 ≤ N := by omega
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN₁
  have hn : 0 < (N:ℝ) := zero_lt_one.trans_le hn1
  let _ : IsProbabilityMeasure (vlasovMeasure D.g s) := hsy.base.isProbabilityMeasure_vlasovMeasure hsy.frame (profileTimeInterval_subset hs)
  let r := (sc z).r N
  let h := (sc z).h N
  let d := (sc z).d
  have hr : 0 < r := (hp z hz).1
  have hh : 0 < h := (hp z hz).2.1
  have hh1 : h ≤ 1 := (hq z hz).trans (by simpa only [mul_one] using hsmall)
  have hr1 : r ≤ 1 := (hrh z hz).trans hh1
  have hd0 : 0 ≤ d := hsc.d_nonneg z hz
  let P := cut_sym_p D R N r h s
  obtain ⟨_,hmeas,_,hcent,_,_,_⟩ := hfix N r h s hr hh hh1 hs
  have hsym : ∀ x y : Phase, P x y = P y x :=
    mic_tri_symmetric (cut_sym_Q_comm D R N r) s
  have hmom := HC D.g s N hN₁ P hmeas hsym hcent.1
  have hrow' := ha z hz s hs
  have hsup' := hb z hz s hs
  have hq' : h ≤ Q*(N:ℝ)^(-hsc.delta) := by simpa only [mul_one] using hq z hz
  have hui : (N:ℝ)⁻¹*r^(-1+d) ≤ U*(N:ℝ)^(-hsc.delta) := by simpa only [mul_one] using hu z hz
  have hsqrt : Real.sqrt h ≤ Real.sqrt Q*(N:ℝ)^(-hsc.delta/2) := by
    have H' := Real.sqrt_le_sqrt hq'
    rw [Real.sqrt_mul hQ, Real.sqrt_eq_rpow ((N:ℝ)^(-hsc.delta)), ← Real.rpow_mul hn.le] at H'
    convert H' using 2
    ring
  have hterm₁ : A*(N:ℝ)^η*(Real.sqrt h*r^d) ≤ A*Real.sqrt Q*(N:ℝ)^(-hsc.delta/4) := by
    have hrd := Real.rpow_le_one hr.le hr1 hd0
    calc
      _ ≤ A*(N:ℝ)^η*(Real.sqrt Q*(N:ℝ)^(-hsc.delta/2)) :=
        mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (Real.sqrt_nonneg _) hrd).trans hsqrt) (by positivity)
      _ = A*Real.sqrt Q*(N:ℝ)^(η-hsc.delta/2) := by
        rw [show η-hsc.delta/2 = η+(-hsc.delta/2) by ring,Real.rpow_add hn]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp [η]; linarith [hsc.delta_pos])) (by positivity)
  have hterm₂ : (N:ℝ)⁻¹*(B*(N:ℝ)^η*r^(-1+d)) ≤ B*U*(N:ℝ)^(-hsc.delta/4) := by
    calc
      _ = B*(N:ℝ)^η*((N:ℝ)⁻¹*r^(-1+d)) := by ring
      _ ≤ B*(N:ℝ)^η*(U*(N:ℝ)^(-hsc.delta)) := mul_le_mul_of_nonneg_left hui (by positivity)
      _ = B*U*(N:ℝ)^(η+(-hsc.delta)) := by rw [Real.rpow_add hn]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp [η]; linarith [hsc.delta_pos])) (by positivity)
  have hclamp : (fun X : Config N => mshPClamp D.T h (cut_sym_Q D R N r)
      D.flow.Φ s X) = pairKernelAverage P := by
    funext X
    unfold mshPClamp
    rw [indc_micClamp_of_mem hs]
    rfl
  change eLpNorm (fun X : Config N => mshPClamp D.T h (cut_sym_Q D R N r)
      D.flow.Φ s X) _ _ ≤ _
  rw [hclamp]
  refine hmom.trans ?_
  refine (show _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (A*(N:ℝ)^η*(Real.sqrt h*r^d)) +
      ENNReal.ofReal (N:ℝ)⁻¹ * ENNReal.ofReal (B*(N:ℝ)^η*r^(-1+d))) from by gcongr <;> first | exact hrow' | exact hsup').trans ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hn.le),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC.le]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left (add_le_add hterm₁ hterm₂) hC.le).trans_eq (by ring)

set_option maxHeartbeats 600000 in
theorem cut_sym_P_tail (D : CutTrial)
    (R : ℕ → ℝ) (hsy : cut_sym_data D R) (hfix : cut_sym_fixed D R)
    {K : Set ℝ} {sc : ℝ → MidScales} (h : ShellMidScaleData K sc)
    (hrow : cut_sym_P_row D R K sc) (hsup : cut_sym_P_sup D R K sc)
    (a : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Set.Icc (0:ℝ) D.T,
      (productLaw D.g s N).real {X : Config N | (N:ℝ)^(-h.delta/8)/2<
        |mshPClamp D.T ((sc z).h N) (cut_sym_Q D R N ((sc z).r N)) D.flow.Φ s X|}
         ≤  C*(N:ℝ)^(-a) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (4*a/h.delta)
  let l := n+1
  have hl : 1 ≤ l := by unfold l; omega
  have hδ := h.delta_pos
  have hl' : a ≤ h.delta*(l:ℝ)/4 := by
    have hn' : 4*a ≤ (n:ℝ)*h.delta := (div_le_iff₀ hδ).mp hn
    have hnl : (n:ℝ) ≤ (l:ℝ) := by exact_mod_cast Nat.le_succ n
    nlinarith only [hn',mul_le_mul_of_nonneg_right hnl hδ.le]
  obtain ⟨C,hC,HC⟩ := cut_sym_P_moment D R hsy hfix h hrow hsup l hl
  refine ⟨(2*C)^(2*l),by positivity,?_⟩
  filter_upwards [HC,eventually_ge_atTop (1:ℕ)] with N hm hN z hz s hs
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0<(N:ℝ) := by linarith
  have hlam : 0<(N:ℝ)^(-h.delta/8)/2 := by positivity
  have H := indc_markov (productLaw D.g s N) (fun X : Config N=>mshPClamp D.T ((sc z).h N)
    (cut_sym_Q D R N ((sc z).r N)) D.flow.Φ s X) hl
    (mul_nonneg hC (by positivity)) hlam (hm z hz s hs)
  refine H.trans ?_
  have heq : C*(N:ℝ)^(-h.delta/4)/((N:ℝ)^(-h.delta/8)/2)=2*C*(N:ℝ)^(-h.delta/8) := by
    calc _ = 2*C*((N:ℝ)^(-h.delta/4)/(N:ℝ)^(-h.delta/8)) := by ring
      _ = _ := by rw [←Real.rpow_sub hn0]; congr 1; ring
  rw [heq,mul_pow,←Real.rpow_natCast ((N:ℝ)^(-h.delta/8)),←Real.rpow_mul hn0.le]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 ?_) (by positivity)
  push_cast
  linarith

end RieszChaos.ProofsB
