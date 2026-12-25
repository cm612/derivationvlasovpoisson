module

public import ChaosF.Section7.Proofs.ArrProbeGlue
public import ChaosF.Section7.Proofs.ArrProbeMotion
public import ChaosF.Section7.Proofs.ArrProbeDirect
public import ChaosF.Section7.Proofs.ArrProbeMesh
public import ChaosF.Section7.Proofs.ArrProbeUnion
public import ChaosF.Section6.Proofs.ProbeEvent

/-! # Joint fine visits in a short window `[b, b + σ]` -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6
open scoped ENNReal

/-- A mesh of spacing `z / w` on the short window `[b, b + σ]`, with at most
`2 + σ W / z` points when `w ≤ W`. -/
theorem stg_fix_mesh {b σ w W z : ℝ} (hw : 0 < w) (hwW : w ≤ W) (hz : 0 < z) (hσ : 0 ≤ σ)
    (S : Set ℝ) (hS : S ⊆ Icc b (b + σ)) :
    ∃ G : Finset ℝ, (G.card : ℝ) ≤ 2 + σ * W / z ∧ (∀ s ∈ G, s ∈ Icc b (b + σ)) ∧
      ∀ t ∈ S, ∃ s ∈ G, |s - t| ≤ z / w := by
  classical
  by_cases hSn : S.Nonempty
  · obtain ⟨a, ha⟩ := hSn
    have hδ : 0 < z / w := div_pos hz hw
    let m := ⌈σ / (z / w)⌉₊
    let node := fun j : ℕ => min (b + σ) (b + (j : ℝ) * (z / w))
    let G := (Finset.range (m + 1)).image node
    refine ⟨G, ?_, ?_, ?_⟩
    · have hcard : G.card ≤ m + 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
      have hcardR : (G.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hcard
      have hm : (m : ℝ) < σ / (z / w) + 1 := Nat.ceil_lt_add_one (div_nonneg hσ hδ.le)
      have hratio : σ / (z / w) ≤ σ * W / z := by
        rw [div_div_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwW hσ) hz.le
      linarith only [hcardR, hm, hratio]
    · intro s hs
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
      have hleft : b ≤ node j :=
        le_min (le_add_of_nonneg_right hσ)
          (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hδ.le))
      exact ⟨hleft, min_le_left _ _⟩
    · intro t ht
      have ht' := hS ht
      obtain ⟨j, hj, htj, hjt⟩ := vp_mesh_index b σ (z / w) t hδ ht'.1 ht'.2
      refine ⟨node j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩, ?_⟩
      have hleft : t ≤ node j := le_min ht'.2 htj
      have hright : node j ≤ t + z / w := (min_le_right _ _).trans hjt
      change |node j - t| ≤ z / w
      rw [abs_of_nonneg (sub_nonneg.mpr hleft)]
      linarith only [hright]
  · refine ⟨∅, ?_, by simp, ?_⟩
    · have h0 : 0 ≤ σ * W / z := div_nonneg (mul_nonneg hσ (hw.trans_le hwW).le) hz.le
      simp only [Finset.card_empty, Nat.cast_zero]
      linarith
    · intro t ht
      exact (hSn ⟨t, ht⟩).elim

/-- Union over the choices of mesh points, with a general per-tuple card bound `D`. -/
theorem stg_fix_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {k : ℕ} {D R z C : ℝ} (hR : 0 < R) (hz : 0 < z) (hC : 0 ≤ C)
    (G : Fin k → Finset ℝ) (hcard : ∀ i, ((G i).card : ℝ) ≤ D)
    (A : (Fin k → ℝ) → Set Ω) (B : Set Ω)
    (hcover : ∀ x ∈ B, ∃ t : Fin k → ℝ, (∀ i, t i ∈ G i) ∧ x ∈ A t)
    (hvol : ∀ t, (∀ i, t i ∈ G i) → μ (A t) ≤ ENNReal.ofReal ((C * (z / R) ^ 3) ^ k)) :
    μ B ≤ ENNReal.ofReal ((D * (C * (z / R) ^ 3)) ^ k) := by
  let J := Fintype.piFinset G
  let p := C * (z / R) ^ 3
  have hp : 0 ≤ p := by
    dsimp [p]
    positivity
  have hJ : (J.card : ℝ) ≤ D ^ k := arr_probe_grid_card G D hcard
  have hsub : B ⊆ ⋃ t ∈ J, A t := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := hcover x hx
    exact mem_iUnion₂.mpr ⟨t, Fintype.mem_piFinset.mpr ht, hxt⟩
  calc
    μ B ≤ μ (⋃ t ∈ J, A t) := measure_mono hsub
    _ ≤ ∑ t ∈ J, μ (A t) := measure_biUnion_finset_le J A
    _ ≤ ∑ _t ∈ J, ENNReal.ofReal (p ^ k) :=
      Finset.sum_le_sum fun t ht => hvol t (Fintype.mem_piFinset.mp ht)
    _ = ENNReal.ofReal ((J.card : ℝ) * p ^ k) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (D ^ k * p ^ k) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hJ (pow_nonneg hp _))
    _ = _ := by rw [← mul_pow]

/-- Joint fine visits over the short window `[b, b + σ]`, with the candidate
times of each pair in a grid of spacing `z / w e`. -/
theorem stg_fix_grid {F : Pred} {N k : ℕ} (s : ℝ) (Zh : Config N) (M : Fin k → Fin N × Fin N)
    (hM : IsMatching M) (j : Fin k ↪ Fin N) (hj : ∀ e, j e = (M e).1)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hsmall : 4 * scTau N + 2 * ((8748 * max 0 (Bs 1) + 364) / gz 1 N +
      6 * Cf * scTau N ^ 2) ≤ 1 / 4)
    (w : Fin k → ℝ) {b σ z κ K u : ℝ} (hb : s ≤ b) (hσ : 0 ≤ σ) (hT : b + σ ≤ F.θ)
    (hz : 0 < z) (hzR : z ≤ scRf N) (hκ : 0 < κ) (hK : 0 ≤ K)
    (hw : ∀ e, scBf N / 4 ≤ w e) (hwu : ∀ e, w e ≤ 3 * u) :
    let y := fun (x : Fin k → Pos) (e : Fin k) (t : ℝ) =>
      (F.dz s (Zh - arrShift (Finset.univ.image j) (scRf N) (Function.extend j x 0))
        (M e).1 (M e).2 t).1
    volume {x : Fin k → Pos | (∀ e, ‖x e‖ ≤ 1) ∧ ∀ e,
      (∀ t ∈ Icc b (b + σ), ∀ t' ∈ Icc b (b + σ), ‖y x e t - y x e t'‖ ≤ K * w e * |t - t'|) ∧
      ∃ t ∈ Icc b (b + σ) ∩ probeTimeSet (F := F) s Zh (M e).1 (M e).2, ‖y x e t‖ ≤ κ * z} ≤
      ENNReal.ofReal ((3 * (1 + σ * u / z) * ((4 * (K + κ)) ^ 3 * (z / scRf N) ^ 3)) ^ k) := by
  classical
  intro y
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hb₀ : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hw0 (e : Fin k) : 0 < w e := (by positivity : 0 < scBf N / 4).trans_le (hw e)
  let S := fun e => Icc b (b + σ) ∩ probeTimeSet (F := F) s Zh (M e).1 (M e).2
  have hS (e : Fin k) : S e ⊆ Icc b (b + σ) := fun t ht => ht.1
  have hcb : 2 + σ * (3 * u) / z ≤ 3 * (1 + σ * u / z) := by
    have h3 : σ * (3 * u) / z = 3 * (σ * u / z) := by ring
    linarith
  have hmesh (e : Fin k) : ∃ G : Finset ℝ, (G.card : ℝ) ≤ 3 * (1 + σ * u / z) ∧
      (∀ t ∈ G, t ∈ Icc b (b + σ)) ∧ ∀ t ∈ S e, ∃ u' ∈ G, |u' - t| ≤ z / w e := by
    obtain ⟨G, h1, h2, h3⟩ := stg_fix_mesh (hw0 e) (hwu e) hz hσ (S e) (hS e)
    exact ⟨G, h1.trans hcb, h2, h3⟩
  choose G hcard hG hcover using hmesh
  let r₀ := (K + κ) * z
  let C := (4 * (K + κ)) ^ 3
  let A := fun (t : Fin k → ℝ) =>
    {x : Fin k → Pos | (∀ e, ‖x e‖ ≤ 1) ∧ ∀ e, ‖y x e (t e)‖ ≤ r₀}
  have hr₀ : 0 ≤ r₀ := mul_nonneg (add_nonneg hK hκ.le) hz.le
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hvol (t : Fin k → ℝ) (ht : ∀ e, t e ∈ G e) :
      volume (A t) ≤ ENNReal.ofReal ((C * (z / scRf N) ^ 3) ^ k) := by
    have htimes (e : Fin k) : t e ∈ Icc s F.θ :=
      ⟨hb.trans (hG e (t e) (ht e)).1, (hG e (t e) (ht e)).2.trans hT⟩
    have hrad : (4 * r₀ / scRf N) ^ 3 = C * (z / scRf N) ^ 3 := by
      have he : 4 * r₀ / scRf N = (4 * (K + κ)) * (z / scRf N) := by
        dsimp [r₀]
        ring
      rw [he, mul_pow]
    calc
      _ ≤ ∏ _e : Fin k, ENNReal.ofReal (4 * r₀ / scRf N) ^ 3 :=
        arr_probe_direct s Zh M hM j hj t (fun _ => r₀) P Bs T pad Cf cf h hexp hsmall
          htimes (fun _ => hr₀) hR hτ
      _ = _ := by
        rw [Fin.prod_const, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 4 * r₀ / scRf N),
          hrad, ← ENNReal.ofReal_pow (mul_nonneg hC (pow_nonneg (div_nonneg hz.le hR.le) _))]
  refine stg_fix_union volume hR hz hC G hcard A _ ?_ hvol
  rintro x ⟨hx, hvis⟩
  have hgrid (e : Fin k) : ∃ t ∈ G e, ‖y x e t‖ ≤ r₀ :=
    arr_probe_mesh_cover (hw0 e) hK (S e) (hS e) (G e) (hG e) (hcover e)
      (y x e) (hvis e).1 (hvis e).2
  choose t ht hhit using hgrid
  exact ⟨t, ht, hx, hhit⟩

/-- The fine-visit volume over the short window `[b, b + σ]`. -/
theorem stg_fix_fine_grid {F : Pred} {N k : ℕ} (s : ℝ) (Zh : Config N) (M : Fin k → Fin N × Fin N)
    (hM : IsMatching M) (j : Fin k ↪ Fin N) (hj : ∀ e, j e = (M e).1)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hsmall : 4 * scTau N + 2 * ((8748 * max 0 (Bs 1) + 364) / gz 1 N +
      6 * Cf * scTau N ^ 2) ≤ 1 / 4)
    {b σ z κ u : ℝ} (hb : s ≤ b) (hσ : 0 ≤ σ) (hT : b + σ ≤ F.θ) (hz : 0 < z)
    (hzρ : z ≤ scRho N) (hzR : z ≤ scRf N) (hκ : 0 < κ) (hκρ : κ * scRho N ≤ scRf N)
    (hd : 2 * Cf * scTau N ≤ scBf N / 8)
    (hs : 2 * Cf * scTau N + 2 * (scRf N / scTau N) ≤ scBf N / 2)
    (hr : 16 * scRf N ≤ scBf N)
    (hfast : ∀ e, scBf N / 4 ≤ ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖)
    (hslow : ∀ e, ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖ ≤ 3 * u) :
    let Z := fun x : Fin k → Pos =>
      Zh - arrShift (Finset.univ.image j) (scRf N) (Function.extend j x 0)
    volume {x : Fin k → Pos | (∀ e, ‖x e‖ ≤ 1) ∧ ∀ e,
      scBf N / 2 ≤ ‖(F.rel s (Z x) (M e).1 (M e).2 F.α).2‖ ∧
      ∃ t ∈ Icc b (b + σ), ‖(F.dz s (Z x) (M e).1 (M e).2 t).1‖ ≤ κ * z} ≤
      ENNReal.ofReal ((3 * (1 + σ * u / z) * ((4 * (4 + κ)) ^ 3 * (z / scRf N) ^ 3)) ^ k) := by
  intro Z
  refine le_trans (measure_mono ?_) (stg_fix_grid s Zh M hM j hj P Bs T pad Cf cf h hexp hsmall
    (fun e => ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖) hb hσ hT hz hzR hκ
    (by norm_num : (0 : ℝ) ≤ 4) hfast hslow)
  rintro x ⟨hx, he⟩
  refine ⟨hx, ?_⟩
  intro e
  let ξ := glue M 0 (fun d => (x d, 0))
  have hξ : ∀ i, ‖ξ i‖ ≤ 1 := probe_glue_unit _ _ _
  have hz' : Z x = shift Zh ξ := arr_probe_glue M hM j hj Zh x hx
  have hz'' : Zh - arrShift (Finset.univ.image j) (scRf N) (Function.extend j x 0) = shift Zh ξ :=
    hz'
  obtain ⟨hf, t, ht, hy⟩ := he e
  rw [hz'] at hf hy
  have hsub := Icc_subset_Icc hb hT
  have hmove := (arr_probe_motion s Zh P Bs T pad Cf cf h hexp hs hr ξ hξ _ _ hf).2
  have hmem := probe_time_support s Zh P Bs T pad Cf cf κ z h hexp hκ.le hzρ hκρ ξ hξ
    (M e).1 (M e).2 (show t ∈ _ from ⟨hsub ht, hy⟩)
  refine ⟨?_, t, ⟨ht, hmem⟩, ?_⟩
  · intro t1 ht1 t2 ht2
    dsimp only
    rw [hz'']
    exact hmove t1 (hsub ht1) t2 (hsub ht2)
  · dsimp only
    rw [hz'']
    exact hy

end ChaosF.Proofs
