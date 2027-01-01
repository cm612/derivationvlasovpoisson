module

public import VPFPChaos.Tracking.F2.F2PhiKernel

/-!
# Block F2 support: the `(φ_a * R_t)(X_i(t))` tail conjunct from the H4 bound

Specializes the abstract kernel-average tail of `F2PhiKernel` to the mollifier
`φ_a = trkF1_phiA φ a` and the F2 remainder `trkF2_R`, yielding the exact second tail
conjunct of `trkF2All` from the H4 `eq:exp` bound and the listed measurability,
continuity and constant-absorption hypotheses.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F2

open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.F3
open VPFPChaos.Tracking.S2
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- `a^3 = L^2 / N` for the F1 scale (copied locally under a distinct name). -/
lemma trkF2_a_cube_kernel (N : ℕ) (hN : 2 ≤ N) :
    (trkF1_a N) ^ 3 = (trkF1_L N) ^ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold trkF1_a
  have hx : 0 ≤ (trkF1_L N) ^ 2 / (N : ℝ) := by positivity
  have hstep : (((trkF1_L N) ^ 2 / (N : ℝ)) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) =
      (trkF1_L N) ^ 2 / (N : ℝ) := by
    rw [← Real.rpow_mul hx (1 / 3 : ℝ) (3 : ℝ)]
    have h13 : (1 / 3 : ℝ) * 3 = 1 := by norm_num
    rw [h13, Real.rpow_one]
  rw [← Real.rpow_natCast]
  exact hstep

/-- Before the F1 stopping time, the position of every particle is below `N^J`. -/
lemma trkF2_pos_lt_of_lt_tau {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {Z : ℝ → Config n} {t : ℝ} (i : Fin n)
    (hlt : t < trkF1_tau φ m N b M0 T E Z) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖(Z t i).1‖ < (N : ℝ) ^ (trkF1_J m) := by
  have hnot := trkF3_bad_false_of_lt_tau hlt ht0 htT
  unfold trkF1_bad at hnot
  push_neg at hnot
  exact hnot.2.2.1 i

set_option maxHeartbeats 800000 in
/-- **Second F2 tail conjunct from the exact H4 `eq:exp` bound** (the
`(φ_a * R_t)(X_i(t))` tail).  The only inputs beyond the H4 exponential moment are the
measurability of `R` on the product, of the averaged remainder, of the stopping
indicator, continuity of `y ↦ R_t(y)` on survival, and the constant comparison
`2 B V ≤ C_F exp((C_F - C_H) L^3)` (absorbed into `L0` later). -/
theorem trkF2_phiR_tail_of_H4exp {T m b M0 : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) (hN : 2 ≤ N)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {G : trkF2_FlowMap} {Z : Config n × Noise n → ℝ → Config n}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {y : Pos} {k : Fin 3} (i : Fin n)
    [SFinite (sampleLaw n fIn W)]
    (hχm : AEMeasurable (fun ω => trkF1_chi φ m N b M0 T E (Z ω) t)
      (sampleLaw n fIn W))
    (hRm : AEMeasurable (fun p : (Config n × Noise n) × Pos =>
      trkF2_R φ (trkF1_a N) fIn W γ G N E (Z p.1) t p.2 k)
      ((sampleLaw n fIn W).prod volume))
    (hSm : AEMeasurable (fun ω =>
      trkF2_phiR φ (trkF1_a N) fIn W γ G N E (Z ω) t ((Z ω t i).1) k)
      (sampleLaw n fIn W))
    (hRcont : ∀ ω, trkF1_chi φ m N b M0 T E (Z ω) t = 1 →
      Continuous (fun y : Pos =>
        trkF2_R φ (trkF1_a N) fIn W γ G N E (Z ω) t y k))
    {C_H C_F c B V : ℝ} (hCF : C_H + c ≤ C_F) (hCF2 : 2 ≤ C_F)
    (hB0 : 0 ≤ B) (hV0 : 0 ≤ V) (hc : 0 < c)
    (hκ_bound : ∀ x : Pos, trkF1_phiA φ (trkF1_a N) x ≤ B)
    (hV : volume (Metric.ball (0 : Pos)
        ((N : ℝ) ^ (trkF1_J m) + trkF1_a N / 2 + 1)) ≤ ENNReal.ofReal V)
    (hAbsorb : 2 * (B * V) * Real.exp ((C_H - C_F) * (trkF1_L N) ^ 3) ≤
      C_F * Real.exp (-c * (trkF1_L N) ^ 3))
    (hExpH4 : ∀ (y0 : Pos) (ε : ℝ), (ε = 1 ∨ ε = -1) →
      ∫⁻ ω, ENNReal.ofReal
          (trkF1_chi φ m N b M0 T E (Z ω) t *
            Real.exp (ε * (N : ℝ) * (trkF1_a N) ^ 2 *
              trkH4_R φ (trkF1_a N) N E fIn W γ
                (fun r => trkF2_m φ (trkF1_a N) fIn W γ r y0 k)
                (fun s z => gradient (fun v : Pos =>
                  trkF2_u φ (trkF1_a N) W G s t y0 k (z.1, v)) z.2)
                (Z ω) t y0 k)) ∂(sampleLaw n fIn W)
        ≤ ENNReal.ofReal
          (Real.exp (C_H * (N : ℝ) * (trkF1_a N) ^ 3 * trkF1_L N))) :
    (sampleLaw n fIn W) {ω |
        t < trkF1_tau φ m N b M0 T E (Z ω) ∧
          C_F * trkF1_a N * trkF1_L N <
            |trkF2_phiR φ (trkF1_a N) fIn W γ G N E (Z ω) t
              ((Z ω t i).1) k|} ≤
      ENNReal.ofReal (C_F * Real.exp (-c * (trkF1_L N) ^ 3)) := by
  classical
  have ha : 0 < trkF1_a N := trkF2_a_pos N hN
  have hφA : trkA1_Mollifier φ := trkF2_A1_mollifier hφ
  have hφ_eq : trkF1_phiA φ (trkF1_a N) = trkA1_phiA φ (trkF1_a N) := rfl
  have hκ0 : ∀ x, 0 ≤ trkF1_phiA φ (trkF1_a N) x := by
    intro x; rw [hφ_eq]; exact trkA1_phiA_nonneg hφA ha x
  have hκ_cont : Continuous (trkF1_phiA φ (trkF1_a N)) := by
    rw [hφ_eq]; exact trkA1_phiA_continuous hφA (trkF1_a N)
  have hκ_cs : HasCompactSupport (trkF1_phiA φ (trkF1_a N)) := by
    rw [hφ_eq]; exact trkA1_phiA_hasCompactSupport hφA ha
  have hκ_int : ∫ x : Pos, trkF1_phiA φ (trkF1_a N) x = 1 := by
    rw [hφ_eq]; exact trkA1_phiA_integral hφA ha
  have hκ_supp : ∀ x : Pos, trkF1_phiA φ (trkF1_a N) x ≠ 0 → ‖x‖ ≤ trkF1_a N / 2 := by
    intro x hx; rw [hφ_eq] at hx; exact trkA1_phiA_support hφA ha hx
  have hχ01 : ∀ ω : Config n × Noise n,
      trkF1_chi φ m N b M0 T E (Z ω) t = 0 ∨
        trkF1_chi φ m N b M0 T E (Z ω) t = 1 := by
    intro ω; unfold trkF1_chi; split_ifs <;> simp
  have hXb : ∀ ω : Config n × Noise n,
      trkF1_chi φ m N b M0 T E (Z ω) t = 1 →
        ‖(Z ω t i).1‖ ≤ (N : ℝ) ^ (trkF1_J m) := by
    intro ω hχ
    have hlt : t < trkF1_tau φ m N b M0 T E (Z ω) := by
      unfold trkF1_chi at hχ
      by_cases h : t < trkF1_tau φ m N b M0 T E (Z ω)
      · exact h
      · simp [h] at hχ
    exact (trkF2_pos_lt_of_lt_tau i hlt ht.1 ht.2).le
  let R : Config n × Noise n → Pos → ℝ := fun ω y =>
    trkF2_R φ (trkF1_a N) fIn W γ G N E (Z ω) t y k
  have hR_eq : ∀ ω y, trkH4_R φ (trkF1_a N) N E fIn W γ
        (fun r => trkF2_m φ (trkF1_a N) fIn W γ r y k)
        (fun s z => gradient (fun v : Pos =>
          trkF2_u φ (trkF1_a N) W G s t y k (z.1, v)) z.2)
        (Z ω) t y k = R ω y := by
    intro ω y
    dsimp only [R]
    unfold trkH4_R trkF2_R
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hJ : trkH4_Ja φ (trkF1_a N) y (Z ω t j).1 k =
        trkF2_Ja φ (trkF1_a N) y (Z ω t j).1 k := rfl
    rw [hJ]
    congr 1
    refine intervalIntegral.integral_congr fun s _hs => ?_
    change inner ℝ (trkF1_c φ (trkF1_a N) N E (Z ω) s j)
        (gradient (fun v : Pos => trkF2_u φ (trkF1_a N) W G s t y k
          ((Z ω s j).1, v)) (Z ω s j).2) =
      (fderiv ℝ (fun v : Pos => trkF2_u φ (trkF1_a N) W G s t y k
        ((Z ω s j).1, v)) (Z ω s j).2) (trkF1_c φ (trkF1_a N) N E (Z ω) s j)
    rw [real_inner_comm, inner_gradient_left]
  have hExp : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ y : Pos,
      ∫⁻ ω, ENNReal.ofReal
          (trkF1_chi φ m N b M0 T E (Z ω) t *
            Real.exp (ε * (N : ℝ) * (trkF1_a N) ^ 2 * R ω y))
        ∂(sampleLaw n fIn W) ≤
        ENNReal.ofReal (Real.exp (C_H * (N : ℝ) * (trkF1_a N) ^ 3 * trkF1_L N)) := by
    intro ε hε y
    calc ∫⁻ ω, ENNReal.ofReal
          (trkF1_chi φ m N b M0 T E (Z ω) t *
            Real.exp (ε * (N : ℝ) * (trkF1_a N) ^ 2 * R ω y))
          ∂(sampleLaw n fIn W)
        = ∫⁻ ω, ENNReal.ofReal
            (trkF1_chi φ m N b M0 T E (Z ω) t *
              Real.exp (ε * (N : ℝ) * (trkF1_a N) ^ 2 *
                trkH4_R φ (trkF1_a N) N E fIn W γ
                  (fun r => trkF2_m φ (trkF1_a N) fIn W γ r y k)
                  (fun s z => gradient (fun v : Pos =>
                    trkF2_u φ (trkF1_a N) W G s t y k (z.1, v)) z.2)
                  (Z ω) t y k)) ∂(sampleLaw n fIn W) :=
          lintegral_congr fun ω => by rw [← hR_eq ω y]
      _ ≤ _ := hExpH4 y ε hε
  have hχ0 : ∀ ω, 0 ≤ trkF1_chi φ m N b M0 T E (Z ω) t := by
    intro ω; rcases hχ01 ω with h | h <;> simp [h]
  have hχ1 : ∀ ω, trkF1_chi φ m N b M0 T E (Z ω) t ≤ 1 := by
    intro ω; rcases hχ01 ω with h | h <;> simp [h]
  let B' : ℝ := B
  have htail := trkF2_tail_kernel_avg (χ := fun ω =>
      trkF1_chi φ m N b M0 T E (Z ω) t) (R := R)
    (X := fun ω => (Z ω t i).1) (κ := trkF1_phiA φ (trkF1_a N))
    (a := trkF1_a N) (lam := (N : ℝ) * (trkF1_a N) ^ 2)
    (C0 := 1) (K := C_H * (N : ℝ) * (trkF1_a N) ^ 3 * trkF1_L N)
    (Rmax := (N : ℝ) ^ (trkF1_J m)) (B := B) (V := V)
    (δ := C_F * trkF1_a N * trkF1_L N)
    hκ0 hκ_cont hκ_cs hκ_int hκ_bound hB0 (by norm_num) hκ_supp hχ01
    hχm (by simpa using hRm) hXb (by simpa [R] using hRcont)
    (by simpa [R, trkF2_phiR] using hSm)
    (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (le_of_lt (lt_of_lt_of_le zero_lt_two hCF2)) ha.le)
      (le_of_lt (lt_of_lt_of_le zero_lt_one (trkF2_L_ge_one N))))
    (by intro ε hε y; simpa only [one_mul, mul_assoc] using hExp ε hε y) hV hV0
  have hset : {ω : Config n × Noise n |
        t < trkF1_tau φ m N b M0 T E (Z ω) ∧
          C_F * trkF1_a N * trkF1_L N <
            |trkF2_phiR φ (trkF1_a N) fIn W γ G N E (Z ω) t ((Z ω t i).1) k|} =
      {ω : Config n × Noise n |
        trkF1_chi φ m N b M0 T E (Z ω) t = 1 ∧
          C_F * trkF1_a N * trkF1_L N <
            |∫ y : Pos, trkF1_phiA φ (trkF1_a N) ((Z ω t i).1 - y) * R ω y|} := by
    ext ω
    by_cases h : t < trkF1_tau φ m N b M0 T E (Z ω) <;>
      simp [trkF1_chi, h, R, trkF2_phiR]
  rw [hset]
  refine htail.trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hcube : (N : ℝ) * (trkF1_a N) ^ 3 = (trkF1_L N) ^ 2 := by
    rw [trkF2_a_cube_kernel N hN]
    field_simp [show (0:ℝ) < N by exact_mod_cast (by omega : 0 < N)]
  have hexp_eq : C_H * (N : ℝ) * (trkF1_a N) ^ 3 * trkF1_L N -
      (N : ℝ) * (trkF1_a N) ^ 2 * (C_F * trkF1_a N * trkF1_L N) =
      (C_H - C_F) * (trkF1_L N) ^ 3 := by
    have h1 : (N : ℝ) * (trkF1_a N) ^ 2 * (C_F * trkF1_a N * trkF1_L N) =
        C_F * ((N : ℝ) * (trkF1_a N) ^ 3) * trkF1_L N := by ring
    have h2 : C_H * (N : ℝ) * (trkF1_a N) ^ 3 * trkF1_L N =
        C_H * (trkF1_L N) ^ 3 := by
      calc C_H * (N : ℝ) * (trkF1_a N) ^ 3 * trkF1_L N
          = C_H * ((N : ℝ) * (trkF1_a N) ^ 3) * trkF1_L N := by ring
        _ = C_H * ((trkF1_L N) ^ 2) * trkF1_L N := by rw [hcube]
        _ = C_H * (trkF1_L N) ^ 3 := by ring
    rw [h2, h1, hcube]
    ring
  simpa [one_mul, hexp_eq] using hAbsorb

end VPFPChaos.Tracking.F2
