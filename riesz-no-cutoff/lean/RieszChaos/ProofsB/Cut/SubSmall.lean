module

public import RieszChaos.ProofsB.Cut.SubAssemblyData
public import RieszChaos.ProofsB.Cut.ClipSmooth
public import RieszChaos.ProofsB.Cut.CoulAdd
public import RieszChaos.ProofsB.Cut.CoulSmallKernel
public import RieszChaos.ProofsB.Cut.DiscardAssembly
public import RieszChaos.ProofsB.Cut.TrialTransfer

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped Topology

theorem cut_sub_power_vanishes {a : ℝ} (ha : 0 < a) (C : ℝ) :
    Tendsto (fun N : ℕ => C*(N:ℝ)^(-a)) atTop (𝓝 0) := by
  simpa only [Function.comp_apply,mul_zero] using
    ((tendsto_rpow_neg_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C

set_option maxHeartbeats 680000 in
theorem cut_sub_small_stage (D : CutTrial) (hr : D.row = scalesRowSubcritical)
    (h0 : cut_E0) (h8a : cut_E8a) (h8b : cut_E8b)
    (hphys : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, cut_small D N s = cut_sub_small_kernel D N s) :
    cut_sub_decaying_stage D (cut_sub_small_kernel D) := by
  obtain ⟨δ,hδ,HA⟩ := h8a D
  have HS := cut_clip_smooth h0 D
  have HB := h8b D
  obtain ⟨n,HS,HA,HB⟩ := (HS.and (HA.and HB)).exists
  let P := cut_clipped D n
  obtain ⟨A,hA,HA⟩ := HA (δ/2) (by positivity)
  obtain ⟨B,hB,HB⟩ := HB ((4:ℝ)/1000) (by norm_num)
  have H : ∀ᶠ N : ℕ in atTop, SmoothSymmetricCorrection D.T (D.S N) (P N) ∧
      ∀ s ∈ Icc 0 D.T, MicroIntegrable D.T (D.F N) (D.S N) (P N) (cut_sub_small_kernel D N) s ∧
        cut_sub_stage_error D N (P N) (cut_sub_small_kernel D N) s ≤
          2*cut_threshold N + A*(N:ℝ)^(-(δ/2)) + B*(N:ℝ)^(-(4:ℝ)/1000) := by
    filter_upwards [HS,HA,HB,hphys,eventually_ge_atTop (1:ℕ)] with N HS HA HB hphys hN
    refine ⟨HS.1,fun s hs => ?_⟩
    obtain ⟨_,_,_,hMI,_,hRes⟩ := HA s hs
    obtain ⟨hE,hErr⟩ := HB s hs
    have hn0 : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    have hd : (D.row.d:ℝ) ≠ 0 := by rw [hr]; norm_num [scalesRowSubcritical]
    rw [ite_eq_right hd, mul_assoc,← Real.rpow_add hn0] at hRes
    have heδ : δ/2 + -δ = -(δ/2) := by ring
    rw [heδ] at hRes
    rw [S11.transcostHscale,ite_eq_right hd,one_mul,mul_assoc,← Real.rpow_add hn0] at hErr
    norm_num at hErr
    rw [hphys s hs] at hE hErr
    let X := fun Z => particleTransportDerivative D.T (D.S N) (P N) s Z +
      pairKernelAverage (cut_Q D N s) Z
    let Y := fun Z : Config N => pairKernelAverage (cut_sub_small_kernel D N s) Z -
      pairKernelAverage (cut_Q D N s) Z
    let W := fun Z => particleTransportDerivative D.T (D.S N) (P N) s Z +
      pairKernelAverage (cut_sub_small_kernel D N s) Z
    have hW : W = fun Z => X Z + Y Z := by
      funext Z
      dsimp only [X,Y,W]
      ring
    refine ⟨⟨hMI.1,?_⟩,?_⟩
    · change Integrable W _
      rw [hW]
      exact hMI.2.add hE
    · have hSup : configSupNorm (P N s) ≤ 2*cut_threshold N :=
        csSup_le (range_nonempty _) (by rintro _ ⟨Z,rfl⟩; exact HS.2 s Z)
      have hL : configL1Norm (D.F N) s W ≤ configL1Norm (D.F N) s X + configL1Norm (D.F N) s Y := by
        rw [hW]
        exact cut_coul_first_add hMI.2 hE
      exact (add_le_add hSup (hL.trans (add_le_add hRes hErr))).trans_eq (by ring)
  refine ⟨P,H.mono (fun _ h => ⟨h.1,fun s hs => (h.2 s hs).1⟩),?_⟩
  intro ε hε
  have hlim : Tendsto (fun N : ℕ =>
      2*cut_threshold N + A*(N:ℝ)^(-(δ/2)) + B*(N:ℝ)^(-(4:ℝ)/1000)) atTop (𝓝 0) := by
    have h := ((cut_sub_power_vanishes (by norm_num : (0:ℝ) < 1/200) 2).add
      (cut_sub_power_vanishes (by positivity : (0:ℝ) < δ/2) A)).add
        (cut_sub_power_vanishes (by norm_num : (0:ℝ) < 4/1000) B)
    simpa only [cut_threshold,neg_div,zero_add] using h
  filter_upwards [H,hlim.eventually (Iic_mem_nhds hε)] with N H hεN
  exact fun s hs => (H.2 s hs).2.trans hεN

theorem cut_sub_small_score (D : CutTrial) (hD : cut_is_score D)
    (hr : D.row = scalesRowSubcritical) (h0 : cut_E0) (h8a : cut_E8a) (h8b : cut_E8b) :
    cut_sub_decaying_stage D (cut_sub_small_kernel D) := by
  refine cut_sub_small_stage D hr h0 h8a h8b ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  intro s hs
  funext z w
  unfold cut_small cut_sub_small_kernel cut_sub_regular_kernel
  rw [hD.2.1 N,hD.2.2 N,hr]
  exact cut_coul_small_kernel hD.1.toBaseProfile.toC2 D.hα
    (profileTimeInterval_subset hs) D.hχ (signRstar_pos scalesRowSubcritical hN) z w

end RieszChaos.ProofsB
