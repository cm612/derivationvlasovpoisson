module

public import ChaosF.Section7.Proofs.ArrPositiveTest
public import ChaosF.Section7.Proofs.ArrRepeatSetup
public import ChaosF.Section7.Proofs.OutORepeatMean
public import ChaosF.Section7.Proofs.ArrRepeatMeas
public import ChaosF.Section7.Proofs.OutORepeatShift

/-! # The positive tuple test with a repeated source -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical S6 S7
open scoped ENNReal

private lemma out_o_occ_sum_meas {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s a b : ℝ} (hs : s ∈ paddedWindow T pad) (hab : a ≤ b)
    (hw : Icc a b ⊆ paddedWindow T pad) (i : Fin 3)
    (G : Finset ℝ) (coef : ℝ → ℝ≥0∞) (rad : ℝ → ℝ) :
    Measurable (fun w : Fin 3 → Phase => ∑ r ∈ G, coef r * signedOcc φ s a b (w i) (rad r) (w 2)) := by
  let m (w : Fin 3 → Phase) : Phase × Phase := (w i, w 2)
  have hm : Measurable m := (measurable_pi_apply i).prodMk (measurable_pi_apply 2)
  let X (r : ℝ) (w : Fin 3 → Phase) := coef r * signedOcc φ s a b (w i) (rad r) (w 2)
  have hX (r : ℝ) : Measurable (X r) :=
    ((arr_signed_occ_joint hφ hs hab hw (rad r)).comp hm).const_mul (coef r)
  exact Finset.measurable_sum G (f := X) (fun r _ => hX r)

set_option backward.isDefEq.respectTransparency false in
theorem out_o_majorant_meas {N : ℕ} {F : Pred} {L : Restart N} {b : Bool}
    {pad Cf cf : ℝ} (h : arr_RepSetup F L b pad Cf cf)
    (hmid : L.I.b ≤ L.T')
    (hW : Icc (L.I.a-L.I.h) L.T' ⊆ paddedWindow F.E.T pad)
    (j : Fin 3) (G J : Finset ℝ) : Measurable (out_o_majorant F L b j G J) := by
  have h₁ : L.I.a-L.I.h ≤ L.I.b := by linarith [h.order, h.hpos]
  have hleft : Icc (L.I.a-L.I.h) L.I.b ⊆ paddedWindow F.E.T pad :=
    (Icc_subset_Icc le_rfl hmid).trans hW
  have hright : Icc L.I.b L.T' ⊆ paddedWindow F.E.T pad :=
    (Icc_subset_Icc h₁ le_rfl).trans hW
  let X (w : Fin 3 → Phase) : ℝ≥0∞ := ∑ r ∈ G, ENNReal.ofReal (32*charge N/r^2) *
    signedOcc F.E.φ (L.I.from' b) (L.I.a-L.I.h) L.I.b (w 0) (4*r) (w 2)
  let Y (w : Fin 3 → Phase) : ℝ≥0∞ := ∑ v ∈ J, ENNReal.ofReal (8*charge N*scTau N/v^3) *
    signedOcc F.E.φ (L.I.from' b) L.I.b L.T' (w j) (8*v) (w 2)
  have hx : Measurable X :=
    out_o_occ_sum_meas h.env.flow h.padded h₁ hleft 0 G _ _
  have hy : Measurable Y :=
    out_o_occ_sum_meas h.env.flow h.padded hmid hright j J _ _
  have he : out_o_majorant F L b j G J = fun w => X w * Y w := by funext w; rfl
  rw [he]
  exact hx.fun_mul hy

noncomputable def out_o_rep_mass {N : ℕ} (L : Restart N) : ℝ :=
  (N:ℝ)^3*(scTau N*scRf N^2)*(charge N^2*scTau N)

def out_o_RepTest {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (κ A : ℝ) (S : Finset (Fin N)) (j : Fin 3) : Prop :=
  ∃ (D : Finset (Fin N)), (∀ i ∈ S, i ∉ D) ∧ ∃ C ∈ Ioc 0 A, ∃ B ∈ Ioc 0 A,
    arr_PositiveTest F L b Z D κ C (out_o_rep_weight F L b j) (B*out_o_rep_mass L)

theorem out_o_rep_pos (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      N₀ ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) →
      ∀ j : Fin 3, j ≠ 2 → arr_Positive F L b (out_o_rep_weight F L b j)
        (C*logScale N^10*out_o_rep_mass L) := by
  obtain ⟨C,hC,n₁,hmean⟩ := out_o_repeat_mean P hP Bs T pad Cf cf
  obtain ⟨n₂,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  obtain ⟨n₃,hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨n₄,hscale⟩ := arr_probe_scales Cf 1 one_pos Bs
  refine ⟨C,hC,n₁+n₂+n₃+n₄+3,?_⟩
  intro F N L b hN h ho j hj
  obtain ⟨A,hok⟩ := ho
  obtain ⟨G,J,hg⟩ := arr_rep_grid N (by omega)
  have hw := hwin N (by omega) F _ h
  have hp : scTau N < pad := by linarith [(hpad F N _ (by omega) h).1,h.env.data.pad_pos]
  have hs := arr_rep_setup hw hok hp
  obtain ⟨hexp,_,_,_,_,hr⟩ := hscale N (by omega) h.two
  have hhτ := (arr_rep_time h.two hok).2
  have hτpad := (hpad F N _ (by omega) h).1
  have hW : Icc (L.I.a-L.I.h) L.T' ⊆ paddedWindow F.E.T pad := by
    intro u hu
    have hp₀ := h.env.data.pad_pos
    exact ⟨by linarith [hu.1,hok.start,h.ok.start],
      by linarith [hu.2,hok.stop,h.ok.stop]⟩
  have hH := out_o_majorant_meas hs hok.suffix hW j G J
  have hQ := arr_rep_speed_meas (n:=1) hs (8*logScale N^2)
  refine ⟨?_,out_o_majorant F L b j G J,arr_rep_speed F L b (n:=1) (8*logScale N^2),
    hH,hQ,?_,?_⟩
  · have ht : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hR : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hh := hs.hpos
    unfold out_o_rep_mass
    positivity
  · obtain ⟨hh,ht⟩ := arr_rep_time h.two hok
    have ht' : L.I.InTime F.E.T :=
      ⟨h.ok.start.trans hok.start,hok.order,(hok.suffix.trans hok.stop).trans h.ok.stop,hok.len⟩
    have hlow : ((N:ℝ)^10)⁻¹ ≤ L.I.h := by
      have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      rw [← Real.rpow_natCast,← Real.rpow_neg (by positivity)]
      rcases hok.level with he|he <;> rw [he.1] <;>
        exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
    have hsmall : Cf*(2*L.I.h)^2 ≤ 1/4 := by
      have hc := h.env.data.C_pos
      have hτ := hh.trans_le ht
      calc
        _ ≤ Cf*(2*scTau N)^2 := by gcongr
        _ ≤ ((1+Cf)*scTau N)^2 := by linarith only [sq_nonneg ((Cf-1)*scTau N)]
        _ ≤ (1/2:ℝ)^2 := by gcongr; exact hw.small
        _ = _ := by norm_num
    exact out_o_rep_shift P Bs T pad Cf cf h hw ht' hh (ht.trans hw.short) hlow
      (ht.trans hp.le) hsmall (hok.start.trans hok.order) hok.stop hexp hr hg j hj
  · have hm := hmean F N L b (by omega) h hs hok.suffix hok.stop G J hg j hj hH (arr_rep_speed_meas (n:=0) hs _)
    unfold out_o_rep_mass
    simpa only [mul_assoc] using hm

theorem out_o_rep_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0 < a) (j : Fin 3) (hj : j ≠ 2) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ A _ _ S => out_o_RepTest F L b Z κ A S j := by
  intro Cl ml Ct mt
  obtain ⟨C,hC,n₁,hpos⟩ := out_o_rep_pos P hP Bs T pad Cf cf
  obtain ⟨A,hA,m,n₂,htest⟩ := arr_positive_test P hP Bs T pad Cf cf κ a (by linarith) ha 1
  refine ⟨A+C,1,add_pos hA hC,one_pos,m+10,n₁+n₂,?_⟩
  intro F N L b hN h hok
  have hg := hpos F N L b (by omega) h ⟨_,hok⟩ j hj
  obtain ⟨G,hG,hgood⟩ := htest F N L b (by omega) h ⟨_,hok⟩ _ _ hg
  refine ⟨G,hG,?_⟩
  intro Z hZ S₀ _ _
  obtain ⟨O,hO,ht⟩ := hgood Z hZ
  have hl := st_logScale_one h.two
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA' : A*logScale N^m ≤ (A+C)*logScale N^(m+10) :=
    mul_le_mul (le_add_of_nonneg_right hC.le) (pow_le_pow_right₀ hl (by omega))
      (by positivity) (by positivity)
  have hC' : C*logScale N^10 ≤ (A+C)*logScale N^(m+10) :=
    mul_le_mul (le_add_of_nonneg_left hA.le) (pow_le_pow_right₀ hl (by omega))
      (by positivity) (by positivity)
  refine ⟨O,hO.trans (mul_le_mul_of_nonneg_right hA' hp),?_⟩
  intro S hS
  exact ⟨O,fun _ hi => (Finset.mem_sdiff.mp (hS hi)).2,_,⟨by positivity,hA'⟩,
    _,⟨by positivity,hC'⟩,ht⟩

end ChaosF.Proofs
