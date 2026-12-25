module

public import ChaosF.Section9.Proofs.LngBMotion
public import ChaosF.Section9.Proofs.LongParams

/-! # Bounds for reference marks transported back to a slab start -/

@[expose] public section

namespace ChaosF.Proofs

open Set
open S3 (Block ref)

private lemma lngA_part_back_deriv {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : S9.Physical D T pad f) (hpad : D.tf < pad)
    {s v : ℝ} (hs : s ∈ Icc 0 D.tf) (hv : v ∈ Icc 0 D.tf) (z : Phase) :
    let Z := fun x => D.φ (D.t₀+x) (D.t₀+s) z
    HasDerivAt Z ((Z v).2, E f (D.t₀+v) (Z v).1) v := by
  have hd := hD.flow.deriv (D.t₀+s) (lngB_shift_mem D hD hpad hs)
    (D.t₀+v) (lngB_shift_mem D hD hpad hv) z
  have hadd : HasDerivAt (fun x : ℝ => D.t₀+x) 1 v := by
    simpa using (hasDerivAt_id v).const_add D.t₀
  simpa [Function.comp_def] using hd.scomp v hadd

lemma lngA_part_mark_norm {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : S9.Physical D T pad f) (hf : ChaosData T pad Cf cf f)
    (hpad : D.tf < pad) (h1 : D.tf ≤ 1) (hN : (4 : ℝ) ≤ N) (hCf : |Cf| + 1 ≤ (N : ℝ)^2)
    (i : Fin N) (hbox : ‖D.γ 0 i‖ ≤ (N : ℝ)^2)
    {s : ℝ} (hs : s ∈ Icc 0 D.tf) (hdev : ∀ v ∈ Icc 0 s, ‖(D.γ v i).2-(D.bar v i).2‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 s) :
    ‖D.φ (D.t₀+t) (D.t₀+s) (D.γ s i)‖ ≤ (N : ℝ)^4 := by
  let C := |Cf| + 1
  have hC : 0 < C := by unfold C; positivity
  have hEC (u : ℝ) (hu : u ∈ paddedWindow T pad) (x : Pos) : ‖E f u x‖ ≤ C :=
    (rg_E_bound hf hu (x, 0)).trans (by unfold C; linarith [le_abs_self Cf])
  have hN3 : 4 * (N : ℝ)^2 ≤ (N : ℝ)^3 := by
    simpa only [pow_succ'] using mul_le_mul_of_nonneg_right hN (sq_nonneg (N : ℝ))
  have hbar0 := lngB_bar_zero D hD hpad i
  have hbarVel (v : ℝ) (hv : v ∈ Icc 0 s) : ‖(D.bar v i).2‖ ≤ 2*(N : ℝ)^2 := by
    have hvD : v ∈ Icc 0 D.tf := ⟨hv.1, hv.2.trans hs.2⟩
    have hΔ := lngB_bar_vel_change D hD hpad hf i hvD
    have hV0 : ‖(D.bar 0 i).2‖ ≤ (N : ℝ)^2 := by
      rw [hbar0]
      exact (norm_snd_le _).trans hbox
    have hCv : Cf*v ≤ C := calc
      _ ≤ C*v := mul_le_mul_of_nonneg_right (by unfold C; linarith [le_abs_self Cf]) hv.1
      _ ≤ C := mul_le_of_le_one_right hC.le (hvD.2.trans h1)
    linarith only [hΔ, hV0, hCv, hCf, norm_sub_norm_le (D.bar v i).2 (D.bar 0 i).2]
  have hbarPos : ‖(D.bar s i).1‖ ≤ (N : ℝ)^3 := by
    have hp (v : ℝ) (hv : v ∈ Icc 0 s) :
        HasDerivWithinAt (fun x => (D.bar x i).1) (D.bar v i).2 (Icc 0 s) v :=
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v
        (lngB_bar_deriv D hD hpad i ⟨hv.1, hv.2.trans hs.2⟩)).hasDerivWithinAt
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hp hbarVel (convex_Icc 0 s)
      (show (0 : ℝ) ∈ Icc 0 s from ⟨le_rfl, hs.1⟩) (show s ∈ Icc 0 s from ⟨hs.1, le_rfl⟩)
    rw [sub_zero, Real.norm_of_nonneg hs.1, hbar0] at hm
    have hpos := mul_le_of_le_one_right (by positivity : 0 ≤ 2*(N : ℝ)^2) (hs.2.trans h1)
    linarith only [hm, hpos, hN3, sq_nonneg (N : ℝ), (norm_fst_le (D.γ 0 i)).trans hbox,
      norm_sub_norm_le (D.bar s i).1 (D.γ 0 i).1]
  have hx := lngB_pos_le D hD hpad hs i hdev
  have hy := hdev s ⟨hs.1, le_rfl⟩
  have hXs : ‖(D.γ s i).1‖ ≤ (N : ℝ)^3 + 1 := by
    linarith only [hx, hbarPos, hs.2.trans h1, norm_sub_norm_le (D.γ s i).1 (D.bar s i).1]
  have hVs : ‖(D.γ s i).2‖ ≤ 2*(N : ℝ)^2 + 1 := by
    linarith only [hy, hbarVel s ⟨hs.1, le_rfl⟩, norm_sub_norm_le (D.γ s i).2 (D.bar s i).2]
  let Z := fun v => D.φ (D.t₀+v) (D.t₀+s) (D.γ s i)
  have hz : Z s = D.γ s i := hD.flow.self _ (lngB_shift_mem D hD hpad hs) _
  have hsub : Icc t s ⊆ Icc 0 D.tf := Icc_subset_Icc ht.1 hs.2
  have hs' : s ∈ Icc t s := ⟨ht.2, le_rfl⟩
  have ht' : t ∈ Icc t s := ⟨le_rfl, ht.2⟩
  have htime (v : ℝ) (hv : v ∈ Icc t s) : ‖v-s‖ ≤ 1 := by
    rw [Real.norm_of_nonpos (sub_nonpos.mpr hv.2)]
    linarith only [hs.2.trans h1, ht.1.trans hv.1]
  have hd (v : ℝ) (hv : v ∈ Icc t s) := lngA_part_back_deriv D hD hpad hs (hsub hv) (D.γ s i)
  have hv' (v : ℝ) (hv : v ∈ Icc t s) :
      HasDerivWithinAt (fun u => (Z u).2) (E f (D.t₀+v) (Z v).1) (Icc t s) v :=
    ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hd v hv)).hasDerivWithinAt
  have hN2 : (1 : ℝ) ≤ (N : ℝ)^2 := one_le_pow₀ (by linarith)
  have hvN (v : ℝ) (hv : v ∈ Icc t s) : ‖(Z v).2‖ ≤ (N : ℝ)^3 := by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hv'
      (fun x hx => hEC _ (lngB_shift_mem D hD hpad (hsub hx)) _) (convex_Icc t s) hs' hv
    rw [hz] at hmv
    have hCv := mul_le_of_le_one_right hC.le (htime v hv)
    linarith only [hmv, hCv, hVs, hN3, hN2, hCf, norm_sub_norm_le (Z v).2 (D.γ s i).2]
  have hx' (v : ℝ) (hv : v ∈ Icc t s) :
      HasDerivWithinAt (fun u => (Z u).1) (Z v).2 (Icc t s) v :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hd v hv)).hasDerivWithinAt
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hx' hvN (convex_Icc t s) hs' ht'
  rw [hz] at hmv
  have hXv := mul_le_of_le_one_right (by positivity : 0 ≤ (N : ℝ)^3) (htime t ht')
  have hN4 : 4 * (N : ℝ)^3 ≤ (N : ℝ)^4 := by
    simpa only [pow_succ'] using mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ (N : ℝ)^3)
  change ‖Z t‖ ≤ (N : ℝ)^4
  rw [Prod.norm_def]
  exact max_le (by linarith only [hmv, hXv, hXs, hN4, hN3, hN2,
    norm_sub_norm_le (Z t).1 (D.γ s i).1]) ((hvN t ht').trans (by linarith only [hN4, hN3, hN2]))

theorem lngA_part_mark (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ {f : ℝ → Phase → ℝ} (D : Block N),
      S9.Physical D T pad f → ChaosData T pad Cf cf f → D.tf < pad → D.tf ≤ 1 →
      ∀ i : Fin N, ‖D.γ 0 i‖ ≤ (N : ℝ)^2 → ∀ s ∈ Icc 0 D.tf,
      (∀ v ∈ Icc 0 s, ‖(D.γ v i).2-(D.bar v i).2‖ ≤ 1) → ∀ t ∈ Icc 0 s,
      ∃ z : Phase, ‖z‖ ≤ (N : ℝ)^4 ∧ ∀ u ∈ Icc s D.tf,
        ref D.φ (D.t₀+t) (u-t) z = D.φ (D.t₀+u) (D.t₀+s) (D.γ s i) := by
  obtain ⟨N₀, hN₀⟩ := S9.lp_absorb (|Cf|+1) 2 (by norm_num)
  refine ⟨N₀+4, ?_⟩
  intro N hbig _ f D hD hf hpad h1 i hbox s hs hdev t ht
  have hN : (4 : ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
  have hCf : |Cf|+1 ≤ (N : ℝ)^2 := by
    simpa only [Real.rpow_two] using hN₀ N (by omega)
  let z := D.φ (D.t₀+t) (D.t₀+s) (D.γ s i)
  refine ⟨z, lngA_part_mark_norm D hD hf hpad h1 hN hCf i hbox hs hdev ht, ?_⟩
  intro u hu
  unfold ref z
  rw [show D.t₀+t+(u-t) = D.t₀+u by ring]
  exact hD.flow.comp _ (lngB_shift_mem D hD hpad ⟨hs.1.trans hu.1, hu.2⟩)
    _ (lngB_shift_mem D hD hpad ⟨ht.1, ht.2.trans hs.2⟩)
    _ (lngB_shift_mem D hD hpad hs) _

end ChaosF.Proofs
