module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp11Err
public import RieszChaos.ProofsB.ZeroSub.Zsp11Split
public import RieszChaos.ProofsB.ZeroSub.Zsp11QtB
public import RieszChaos.ProofsB.ZeroSub.Zsp11HP
public import RieszChaos.ProofsB.ZeroSub.Zsp11DiffB
public import RieszChaos.ProofsB.ZeroSub.Zsp11DiffD
public import RieszChaos.ProofsB.ZeroSub.Zsp11Bridge

/-!
# zsp_11_static_trunc: the truncated static estimate

`Q = Q~ + (Q - Q~)` with the cutoff `Q~ = zsp11_Qt`: the bounded part `Q~` is controlled by
`ZspStaticBdd` (weight `N^(3/64)`), the remainder `Q - Q~` by `zsp11_err` (weight `zsp11e_h`).
The exponents give `N^(3/64) N^(-1/8) ≤ N^(-1/16)`.
-/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}

theorem zsp11_Q_row {μ : Measure Phase} [IsProbabilityMeasure μ] {Q : Phase → Phase → ℝ}
    {g c : Phase → ℝ} (hcont : ∀ z, Continuous (fun u => Q z u)) (hg : Integrable g μ)
    (hb : ∀ z u, |Q z u| ≤ c z * g u) : ∀ z, Integrable (fun u => Q z u) μ :=
  fun z => Integrable.mono' (hg.const_mul (c z)) (hcont z).aestronglyMeasurable
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hb z u)

theorem zsp11_mine_nonneg {G : Phase → ℝ} (hG : ∀ z, 0 < G z) (N : ℕ) (z z' : Phase) :
    0 ≤ ((if G z < 2 / (N : ℝ) ^ 8 then (1 : ℝ) else 0) +
        (if G z' < 2 / (N : ℝ) ^ 8 then (1 : ℝ) else 0) + ((N : ℝ) ^ 2)⁻¹) *
      G z ^ (-(1 / 64 : ℝ)) * G z' ^ (-(1 / 64 : ℝ)) := by
  refine mul_nonneg (mul_nonneg ?_ (Real.rpow_nonneg (hG z).le _)) (Real.rpow_nonneg (hG z').le _)
  refine add_nonneg (add_nonneg ?_ ?_) (by positivity)
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num

/-- The remainder `Q - Q~` satisfies the hypotheses of `zsp11_err`, with weight `WD`. -/
theorem zsp11_D_pack {N : ℕ} {s : ℝ} {I : Set ℝ}
    (S : Zsp11Setting α F I) (hN : 2 ≤ N) (hs : s ∈ I)
    {Q : Phase → Phase → ℝ} {W A Cs Ca Mh Cv : ℝ} (hW : 0 ≤ W) (hA : 1 ≤ A) (hCs : 0 ≤ Cs)
    (hCa0 : 0 ≤ Ca) (hMh : ∀ y : ℝ, |deriv zsp11_h y| ≤ Mh) (hMh0 : 0 ≤ Mh) (hCv0 : 0 ≤ Cv)
    (hQC : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2))
    (hQb1 : ∀ z z', |Q z z'| ≤ W * F N s z ^ (-(1 / 512 : ℝ)) * F N s z' ^ (-(1 / 512 : ℝ)))
    (hQb2 : ∀ z z', ‖RieszChaos.Proofs.beG Q z z'‖ ≤
      W * F N s z ^ (-(1 / 512 : ℝ)) * F N s z' ^ (-(1 / 512 : ℝ)))
    (hcent : ∀ z, ∫ z', Q z z' ∂(vlasovMeasure (F N) s) = 0)
    (hai : Integrable (fun u => F N s u ^ (-(1 / 512 : ℝ))) (vlasovMeasure (F N) s))
    (hCa : ∫ u, F N s u ^ (-(1 / 512 : ℝ)) ∂(vlasovMeasure (F N) s) ≤ Ca)
    (hsi : Integrable (fun u => if F N s u < 2 / (N : ℝ) ^ 8 then F N s u ^ (-(1 / 512 : ℝ))
      else 0) (vlasovMeasure (F N) s))
    (hSm : ∫ u, (if F N s u < 2 / (N : ℝ) ^ 8 then F N s u ^ (-(1 / 512 : ℝ)) else 0)
      ∂(vlasovMeasure (F N) s) ≤ Cs * ((N : ℝ) ^ 2)⁻¹)
    (hV : ∀ z : Phase, ‖gradient (fun w : Pos => Real.log (F N s (z.1, w))) z.2‖ ≤
      Cv * F N s z ^ (-(1 / 512 : ℝ)))
    (hdec : ∀ z : Phase, (1 + ‖z‖) ^ (4 : ℕ) * F N s z ≤ A) :
    ∀ z z' : Phase,
      |Q z z' - zsp11_Qt (vlasovMeasure (F N) s) (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q z z'|
        ≤ (|zsp11_K A Cs Ca| + |zsp11_K2 A Mh Cv Cs Ca|) * W * zsp11e_h (F N s) N z z' ∧
      ‖RieszChaos.Proofs.beG (fun p q => Q p q -
          zsp11_Qt (vlasovMeasure (F N) s) (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q p q) z z'‖
        ≤ (|zsp11_K A Cs Ca| + |zsp11_K2 A Mh Cv Cs Ca|) * W * zsp11e_h (F N s) N z z' := by
  haveI := S.prob N (by omega) s hs
  have hGC : ContDiff ℝ 1 (F N s) := S.smooth N (by omega) s hs
  have hGpos : ∀ z, 0 < F N s z := fun z => S.pos N (by omega) s hs z
  have hGA : ∀ z, F N s z ≤ A := fun z => zsp11_G_le S N (by omega) s hs z hdec
  have hQi : ∀ z, Integrable (fun u => Q z u) (vlasovMeasure (F N) s) :=
    zsp11_Q_row (g := fun u => F N s u ^ (-(1 / 512 : ℝ))) (c := fun z => W * F N s z ^ (-(1 / 512 : ℝ)))
      (fun z => hQC.continuous.comp (continuous_const.prodMk continuous_id)) hai
      (fun z u => hQb1 z u)
  have hKb := zsp11_D_bound (μ := vlasovMeasure (F N) s) (G := F N s) (Q := Q) (N := N) (W := W)
    (A := A) (Cs := Cs) (Ca := Ca) hN hW hA hGA hGpos hGC.continuous hQC hQi hcent hQb1 hai hCa
    hsi hSm hCs hCa0
  have hGb := zsp11_beG_D_bound (μ := vlasovMeasure (F N) s) (G := F N s) (Q := Q) (N := N)
    (W := W) (A := A) (Cs := Cs) (Ca := Ca) (Mh := Mh) (Cv := Cv) (A0 := A) hN hW hA hGA hGpos
    hGC hQC hQi hcent hQb2 hQb1 hai hCa hCa0 hsi hSm hCs hMh hMh0 hCv0 hV hdec
  intro z z'
  have hm0 := zsp11_mine_nonneg hGpos N z z'
  have hKle : zsp11_K A Cs Ca ≤ |zsp11_K A Cs Ca| + |zsp11_K2 A Mh Cv Cs Ca| := by
    linarith [le_abs_self (zsp11_K A Cs Ca), abs_nonneg (zsp11_K2 A Mh Cv Cs Ca)]
  have hK2le : zsp11_K2 A Mh Cv Cs Ca ≤ |zsp11_K A Cs Ca| + |zsp11_K2 A Mh Cv Cs Ca| := by
    linarith [le_abs_self (zsp11_K2 A Mh Cv Cs Ca), abs_nonneg (zsp11_K A Cs Ca)]
  constructor
  · rw [zsp11_e_conv (by omega : 1 ≤ N)]
    have h1 := hKb z z'
    calc _ ≤ zsp11_K A Cs Ca * W * _ := h1
      _ ≤ (|zsp11_K A Cs Ca| + |zsp11_K2 A Mh Cv Cs Ca|) * W * _ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKle hW) hm0
  · rw [zsp11_e_conv (by omega : 1 ≤ N)]
    have h2 := hGb z z'
    calc _ ≤ zsp11_K2 A Mh Cv Cs Ca * W * _ := h2
      _ ≤ (|zsp11_K A Cs Ca| + |zsp11_K2 A Mh Cv Cs Ca|) * W * _ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2le hW) hm0

/-- L11. New: smooth cutoff in the value of `F N s`, recentring, linearity of `beErr`. -/
theorem zsp_11_static_trunc (hα1 : 1 < α) (hα2 : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (D : LinearisedData α T f) (hb : ZspBasic D F) (hs : ZspStaticBdd α T F) :
    ZspStaticTrunc α T F := by
  obtain ⟨Cs, hCs0, hsB⟩ := hs
  obtain ⟨Ce, hCe0, hE⟩ := zsp11_err hα1 hα2 hf H D hb
  have S := zsp11_setting H hb
  have hα0 : 0 < α := by linarith
  have hα3 : α < 3 := lt_of_le_of_lt hα2 (by unfold maxSubcriticalAlpha; norm_num)
  obtain ⟨Cv, hCv0, hVb⟩ := zsp11_hV S
  obtain ⟨Mh, hMh0, hMh⟩ := zsp11_h_deriv_bound
  obtain ⟨A, hA1, hAdec⟩ := zsp11_G_bound S
  obtain ⟨Cw, hCw0, hw⟩ := zsp11_weight_int S (q := 1 / 512) (by norm_num) (by norm_num)
  obtain ⟨Csm, hCsm0, hsm⟩ := zsp11_small_int S (p := 1 / 512) (by norm_num) (by norm_num)
  have hC3 : 0 ≤ 1 + 4 * Cw + 2 * Mh * Cv * (1 + Cw) := by
    have h2 : 0 ≤ 2 * Mh * Cv := mul_nonneg (mul_nonneg (by norm_num) hMh0) hCv0
    linarith [mul_nonneg h2 (by linarith : (0 : ℝ) ≤ 1 + Cw)]
  unfold ZspStaticTrunc
  refine ⟨Cs * (1 + 4 * Cw + 2 * Mh * Cv * (1 + Cw)) +
      Ce * (|zsp11_K A (2 * Csm) Cw| + |zsp11_K2 A Mh Cv (2 * Csm) Cw|), ?_, ?_⟩
  · exact add_nonneg (mul_nonneg hCs0 hC3)
      (mul_nonneg hCe0 (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  intro N hN s hs Q W hW hQs hQC hQb hcent
  have hN1 : 1 ≤ N := by omega
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  haveI : IsProbabilityMeasure (vlasovMeasure (F N) s) := S.prob N hN1 s hs
  have hGpos : ∀ z, 0 < F N s z := fun z => S.pos N hN1 s hs z
  have hdec : ∀ z : Phase, (1 + ‖z‖) ^ (4 : ℕ) * F N s z ≤ A := fun z => hAdec N hN1 s hs z
  have hai : Integrable (fun u => F N s u ^ (-(1 / 512 : ℝ))) (vlasovMeasure (F N) s) :=
    (hw N hN1 s hs).1
  have hCa : ∫ u, F N s u ^ (-(1 / 512 : ℝ)) ∂(vlasovMeasure (F N) s) ≤ Cw :=
    (hw N hN1 s hs).2
  have hQb1 : ∀ z z', |Q z z'| ≤ W * F N s z ^ (-(1 / 512 : ℝ)) * F N s z' ^ (-(1 / 512 : ℝ)) :=
    fun z z' => (hQb z z').1
  have hQb2 : ∀ z z', ‖RieszChaos.Proofs.beG Q z z'‖ ≤
      W * F N s z ^ (-(1 / 512 : ℝ)) * F N s z' ^ (-(1 / 512 : ℝ)) :=
    fun z z' => (hQb z z').2
  have hVN : ∀ z : Phase, ‖gradient (fun w : Pos => Real.log (F N s (z.1, w))) z.2‖ ≤
      Cv * F N s z ^ (-(1 / 512 : ℝ)) := hVb N hN1 s hs
  have hWt0 : 0 ≤ (N : ℝ) ^ (3 / 64 : ℝ) := Real.rpow_nonneg (by linarith) _
  -- the truncated kernel
  obtain ⟨hQt1, hQt2, hQtc, hQtb⟩ := zsp11_Qt_pack S hN hs hW hQs hQC hQb1 hQb2 hai hCw0 hCa
    hMh hMh0 hCv0 hVN hdec
  have hWt : 0 ≤ W * (1 + 4 * Cw + 2 * Mh * Cv * (1 + Cw)) * (N : ℝ) ^ (3 / 64 : ℝ) :=
    mul_nonneg (mul_nonneg hW hC3) hWt0
  have hsBQ := hsB N hN1 s hs
    (zsp11_Qt (vlasovMeasure (F N) s) (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q)
    (W * (1 + 4 * Cw + 2 * Mh * Cv * (1 + Cw)) * (N : ℝ) ^ (3 / 64 : ℝ)) hWt hQt2 hQt1
    (fun z z' => ⟨(hQtb z z').1, (hQtb z z').2⟩) hQtc N hN
  -- the remainder
  have hsi : Integrable (fun u => if F N s u < 2 / (N : ℝ) ^ 8 then F N s u ^ (-(1 / 512 : ℝ))
      else 0) (vlasovMeasure (F N) s) :=
    (hsm N hN1 s hs (2 / (N : ℝ) ^ 8) (by positivity)).1
  have hSm : ∫ u, (if F N s u < 2 / (N : ℝ) ^ 8 then F N s u ^ (-(1 / 512 : ℝ)) else 0)
      ∂(vlasovMeasure (F N) s) ≤ (2 * Csm) * ((N : ℝ) ^ 2)⁻¹ := by
    have h := (hsm N hN1 s hs (2 / (N : ℝ) ^ 8) (by positivity)).2
    have h2 := mul_le_mul_of_nonneg_left (zsp11_small_const hN1) hCsm0
    calc _ ≤ Csm * (2 / (N : ℝ) ^ 8) ^ (1 / 4 : ℝ) := h
      _ ≤ Csm * (2 * ((N : ℝ) ^ 2)⁻¹) := h2
      _ = (2 * Csm) * ((N : ℝ) ^ 2)⁻¹ := by ring
  have hDb := zsp11_D_pack S hN hs hW hA1 (by linarith) hCw0 hMh hMh0 hCv0 hQC hQb1 hQb2 hcent
    hai hCa hsi hSm hVN hdec
  have hWD : 0 ≤ (|zsp11_K A (2 * Csm) Cw| + |zsp11_K2 A Mh Cv (2 * Csm) Cw|) * W :=
    mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hW
  have hDC : ContDiff ℝ 1 (fun p : Phase × Phase =>
      Q p.1 p.2 - zsp11_Qt (vlasovMeasure (F N) s) (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q
        p.1 p.2) := hQC.sub hQt1
  have hEerr := hE N hN s hs
    (fun p q => Q p q - zsp11_Qt (vlasovMeasure (F N) s)
      (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q p q)
    ((|zsp11_K A (2 * Csm) Cw| + |zsp11_K2 A Mh Cv (2 * Csm) Cw|) * W) hWD hDC hDb
  -- the weight comparison for the pair kernel
  have hb0 : (0 : ℝ) < 2 / (N : ℝ) ^ 8 := by positivity
  have hb2 : 2 / (N : ℝ) ^ 8 ≤ 2 := by
    have := one_le_pow₀ (n := 8) hN1r
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hε1 : ((N : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (n := 2) hN1r)
  have hChp : 0 ≤ 4 * A ^ (1 / 64 : ℝ) + A ^ (1 / 64 : ℝ) * A ^ (1 / 64 : ℝ) :=
    add_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _))
  have hprodz : ∀ z z' : Phase, ((|zsp11_K A (2 * Csm) Cw| + |zsp11_K2 A Mh Cv (2 * Csm) Cw|) * W) *
      zsp11e_h (F N s) N z z' ≤
      (((|zsp11_K A (2 * Csm) Cw| + |zsp11_K2 A Mh Cv (2 * Csm) Cw|) * W) *
        (4 * A ^ (1 / 64 : ℝ) + A ^ (1 / 64 : ℝ) * A ^ (1 / 64 : ℝ))) *
        (F N s z ^ (-(1 / 32 : ℝ)) * F N s z' ^ (-(1 / 32 : ℝ))) := by
    intro z z'
    rw [zsp11_e_conv hN1]
    have hA_z := zsp11_G_le S N hN1 s hs z hdec
    have hA_z' := zsp11_G_le S N hN1 s hs z' hdec
    have hp := zsp11_hprod (hGpos z) (hGpos z') hA_z hA_z' hb0 hb2 (by positivity) hε1
    calc _ ≤ ((|zsp11_K A (2 * Csm) Cw| + |zsp11_K2 A Mh Cv (2 * Csm) Cw|) * W) *
          ((4 * A ^ (1 / 64 : ℝ) + A ^ (1 / 64 : ℝ) * A ^ (1 / 64 : ℝ)) *
            F N s z ^ (-(1 / 32 : ℝ)) * F N s z' ^ (-(1 / 32 : ℝ))) :=
          mul_le_mul_of_nonneg_left hp hWD
      _ = _ := by ring
  have hDb' : ∀ z z' : Phase, |Q z z' - zsp11_Qt (vlasovMeasure (F N) s)
      (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q z z'| ≤
      (((|zsp11_K A (2 * Csm) Cw| + |zsp11_K2 A Mh Cv (2 * Csm) Cw|) * W) *
        (4 * A ^ (1 / 64 : ℝ) + A ^ (1 / 64 : ℝ) * A ^ (1 / 64 : ℝ))) *
        (F N s z ^ (-(1 / 32 : ℝ)) * F N s z' ^ (-(1 / 32 : ℝ))) := fun z z' =>
    (hDb z z').1.trans (hprodz z z')
  have hsplitZ := fun Z => zsp11_split S hα0 hα3 hN1 hs hQt1 hDC hWt
    (mul_nonneg hWD hChp) (fun z z' => (hQtb z z').1) hDb'
    Z
  have hIntQ : Integrable (fun Z => beErr α (F N) s Q N Z) (productLaw (F N) s N) :=
    (hsBQ.1.add hEerr.1).congr (ae_of_all _ fun Z => (hsplitZ Z).symm)
  have hpt : ∀ Z, |beErr α (F N) s Q N Z| ≤
      |beErr α (F N) s (zsp11_Qt (vlasovMeasure (F N) s)
        (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q) N Z| +
      |beErr α (F N) s (fun p q => Q p q - zsp11_Qt (vlasovMeasure (F N) s)
        (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q p q) N Z| := fun Z => by
    rw [hsplitZ Z]
    exact abs_add_le _ _
  have hexp : (N : ℝ) ^ (3 / 64 : ℝ) * (N : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 16 : ℝ)) := by
    rw [← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
  have hnn : 0 ≤ Cs * (1 + 4 * Cw + 2 * Mh * Cv * (1 + Cw)) * W :=
    mul_nonneg (mul_nonneg hCs0 hC3) hW
  have key : Cs * (W * (1 + 4 * Cw + 2 * Mh * Cv * (1 + Cw)) * (N : ℝ) ^ (3 / 64 : ℝ)) *
        (N : ℝ) ^ (-(1 / 8 : ℝ)) +
      Ce * ((|zsp11_K A (2 * Csm) Cw| + |zsp11_K2 A Mh Cv (2 * Csm) Cw|) * W) *
        (N : ℝ) ^ (-(1 / 16 : ℝ)) ≤
      (Cs * (1 + 4 * Cw + 2 * Mh * Cv * (1 + Cw)) +
        Ce * (|zsp11_K A (2 * Csm) Cw| + |zsp11_K2 A Mh Cv (2 * Csm) Cw|)) * W *
        (N : ℝ) ^ (-(1 / 16 : ℝ)) := by
    have e := mul_le_mul_of_nonneg_left hexp hnn
    nlinarith [e]
  refine ⟨hIntQ, ?_⟩
  calc ∫ Z, |beErr α (F N) s Q N Z| ∂(productLaw (F N) s N)
      ≤ ∫ Z, (|beErr α (F N) s (zsp11_Qt (vlasovMeasure (F N) s)
          (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q) N Z| +
        |beErr α (F N) s (fun p q => Q p q - zsp11_Qt (vlasovMeasure (F N) s)
          (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q p q) N Z|) ∂(productLaw (F N) s N) :=
        integral_mono hIntQ.abs ((hsBQ.1.abs).add hEerr.1.abs) hpt
    _ = (∫ Z, |beErr α (F N) s (zsp11_Qt (vlasovMeasure (F N) s)
          (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q) N Z| ∂(productLaw (F N) s N)) +
        ∫ Z, |beErr α (F N) s (fun p q => Q p q - zsp11_Qt (vlasovMeasure (F N) s)
          (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q p q) N Z| ∂(productLaw (F N) s N) :=
        integral_add hsBQ.1.abs hEerr.1.abs
    _ ≤ Cs * (W * (1 + 4 * Cw + 2 * Mh * Cv * (1 + Cw)) * (N : ℝ) ^ (3 / 64 : ℝ)) *
          (N : ℝ) ^ (-(1 / 8 : ℝ)) +
        Ce * ((|zsp11_K A (2 * Csm) Cw| + |zsp11_K2 A Mh Cv (2 * Csm) Cw|) * W) *
          (N : ℝ) ^ (-(1 / 16 : ℝ)) :=
        add_le_add hsBQ.2 hEerr.2
    _ ≤ (Cs * (1 + 4 * Cw + 2 * Mh * Cv * (1 + Cw)) +
        Ce * (|zsp11_K A (2 * Csm) Cw| + |zsp11_K2 A Mh Cv (2 * Csm) Cw|)) * W *
        (N : ℝ) ^ (-(1 / 16 : ℝ)) := key

end RieszChaos.ProofsB
