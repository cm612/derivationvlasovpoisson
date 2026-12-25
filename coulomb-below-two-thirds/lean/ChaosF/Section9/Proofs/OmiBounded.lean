module

public import ChaosF.Section4.FrameDefs
public import ChaosF.Section2.Proofs.VirialMain
public import ChaosF.Section2.Proofs.VirialSoftened
public import ChaosF.Barrier.Flow.Kernel
public import ChaosF.Section3.Proofs.SparseCells

/-! # Part F, Section 9: internal work on a bounded set (L11232–11239) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open RepulsiveChaos (activeLabels)

private lemma omi_core_flowKernel (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) :
    General.FlowKernel (coreForce ζ ε) :=
  ChaosF.BarrierProofs.bf_barrierForce_of_formula (coreForce ζ ε) sigmaStar
    (by unfold sigmaStar eta; norm_num) (by unfold sigmaStar eta; norm_num) ζ hζ ε hε.le
    (fun x => by
      rw [ite_eq_right hε.ne']
      unfold coreForce coreProfile
      rfl)

lemma omi_active {N : ℕ} (B : Finset (Fin N)) {a b t : ℝ} (ht : t ∈ Icc a b) :
    activeLabels (fun i => if i ∈ B then a else b + 1) t = B := by
  ext i
  have hlate : ¬ b + 1 ≤ t := by linarith [ht.2]
  by_cases hi : i ∈ B <;> simp [activeLabels, hi, ht.1, hlate]

lemma omi_radius {q ε r F : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (hr : 0 ≤ r)
    (hF : F ≤ q * (8 / (ε + r) ^ 2)) :
    F * r ≤ 8 * (q / ε) := by
  have hden : 0 < (ε + r) ^ 2 := by positivity
  have hgeom : r * ε ≤ (ε + r) ^ 2 := by
    nlinarith [mul_nonneg hr hε.le, sq_nonneg ε, sq_nonneg r]
  calc
    F * r ≤ (q * (8 / (ε + r) ^ 2)) * r := mul_le_mul_of_nonneg_right hF hr
    _ = (8 * q * r) / (ε + r) ^ 2 := by ring
    _ ≤ (8 * q) / ε := by
      rw [div_le_div_iff₀ hden hε]
      calc
        8 * q * r * ε = (8 * q) * (r * ε) := by ring
        _ ≤ (8 * q) * (ε + r) ^ 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 8 * (q / ε) := by ring

lemma omi_pair {q ε r w F : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (hr : 0 ≤ r)
    (hF₀ : 0 ≤ F) (hF : F ≤ q * (8 / (ε + r) ^ 2)) (hs : 0 < Real.sqrt (q / ε)) :
    F * min 1 (r + w) ≤ 8 * (q / ε) + Real.sqrt (q / ε) * (F * (1 + w / Real.sqrt (q / ε))) := by
  let s := Real.sqrt (q / ε)
  change 0 < s at hs
  change F * min 1 (r + w) ≤ 8 * (q / ε) + s * (F * (1 + w / s))
  calc
    F * min 1 (r + w) ≤ F * (r + w) := mul_le_mul_of_nonneg_left (min_le_right _ _) hF₀
    _ = F * r + F * w := mul_add _ _ _
    _ ≤ 8 * (q / ε) + F * w := add_le_add (omi_radius hq hε hr hF) le_rfl
    _ ≤ 8 * (q / ε) + (s * F + F * w) := by linarith [mul_nonneg hs.le hF₀]
    _ = 8 * (q / ε) + s * (F * (1 + w / s)) := by field_simp [hs.ne']

/-- Integrate the pair estimate over the fixed set, with at most `k^2` unordered pairs. -/
lemma omi_virial_integral {N : ℕ} (E : Env) (Z : ℝ → Config N) (hZ : E.Solution Z)
    (hK : General.FlowKernel (E.K N)) (hε : 0 < E.ε N)
    (hKb : ∀ x, ‖E.K N x‖ ≤ 8 / (E.ε N + ‖x‖) ^ 2)
    (hq : 0 < charge N) {a b : ℝ} (hab : a ≤ b) (B : Finset (Fin N)) {k : ℕ} (hB : B.card ≤ k) :
    (∫ u in a..b, ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j),
        charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖ *
          min 1 (‖(Z u i).1 - (Z u j).1‖ + ‖(Z u i).2 - (Z u j).2‖))
      ≤ 8 * (k : ℝ) ^ 2 * (charge N / E.ε N) * (b - a)
        + Real.sqrt (charge N / E.ε N) * (∫ u in a..b, ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j),
          pairAcceleration (E.K N) (Z u) i j *
            (1 + ‖(Z u i).2 - (Z u j).2‖ / Real.sqrt (charge N / E.ε N))) := by
  let p := charge N / E.ε N
  let s := Real.sqrt p
  let F := fun u i j => pairAcceleration (E.K N) (Z u) i j
  let W := fun u i j => F u i j * min 1 (‖(Z u i).1 - (Z u j).1‖ + ‖(Z u i).2 - (Z u j).2‖)
  let V := fun u i j => F u i j * (1 + ‖(Z u i).2 - (Z u j).2‖ / s)
  let M := 8 * (k : ℝ) ^ 2 * p
  let Wsum := fun u => ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j), W u i j
  let Vsum := fun u => ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j), V u i j
  change (∫ u in a..b, Wsum u) ≤ M * (b - a) + s * ∫ u in a..b, Vsum u
  have hp : 0 < p := div_pos hq hε
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hZ.2 t).continuousAt
  have hXc (i : Fin N) : Continuous fun t => (Z t i).1 := ((continuous_apply i).comp hZc).fst
  have hVc (i : Fin N) : Continuous fun t => (Z t i).2 := ((continuous_apply i).comp hZc).snd
  have hFc (i j : Fin N) : Continuous fun t => F t i j :=
    continuous_const.mul (vr_pair_cont hK hZc hZ.1 i j).norm
  have hWc : Continuous Wsum := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hFc i j).mul ?_
    exact continuous_const.min (((hXc i).sub (hXc j)).norm.add ((hVc i).sub (hVc j)).norm)
  have hVsumc : Continuous Vsum := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hFc i j).mul ?_
    exact continuous_const.add (((hVc i).sub (hVc j)).norm.div_const s)
  have hsum (u : ℝ) : Wsum u ≤ M + s * Vsum u := by
    have hBc : (B.card : ℝ) ≤ k := by exact_mod_cast hB
    have hfilt (i : Fin N) : ((B.filter (fun j => i < j)).card : ℝ) ≤ k := by
      exact_mod_cast (Finset.card_filter_le B (fun j => i < j)).trans hB
    have hc (i : Fin N) : (∑ _j ∈ B.filter (fun j => i < j), 8 * p) ≤ (k : ℝ) * (8 * p) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hfilt i) (by positivity)
    calc
      Wsum u ≤ ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j), (8 * p + s * V u i j) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hF₀ : 0 ≤ F u i j := mul_nonneg hq.le (norm_nonneg _)
        exact omi_pair hq.le hε (norm_nonneg _) hF₀
          (mul_le_mul_of_nonneg_left (hKb _) hq.le) hs
      _ = (∑ i ∈ B, ∑ _j ∈ B.filter (fun j => i < j), 8 * p) + s * Vsum u := by
        simp only [Vsum, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ M + s * Vsum u := by
        refine add_le_add ((Finset.sum_le_sum fun i (_ : i ∈ B) => hc i).trans ?_) le_rfl
        rw [Finset.sum_const, nsmul_eq_mul]
        calc
          (B.card : ℝ) * ((k : ℝ) * (8 * p)) ≤ (k : ℝ) * ((k : ℝ) * (8 * p)) :=
            mul_le_mul_of_nonneg_right hBc (by positivity)
          _ = M := by dsimp [M]; ring
  have hVi := hVsumc.intervalIntegrable (μ := volume) a b
  calc
    (∫ u in a..b, Wsum u) ≤ ∫ u in a..b, M + s * Vsum u :=
      intervalIntegral.integral_mono_on hab (hWc.intervalIntegrable a b)
        (intervalIntegrable_const.add (hVi.const_mul s)) (fun u _ => hsum u)
    _ = M * (b - a) + s * ∫ u in a..b, Vsum u := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hVi.const_mul s),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, mul_comm (b - a) M]

/-- The bounded-set estimate with the weighted pair score unfolded. -/
theorem omi_bounded_set (m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, Cutoff E.ζ → BetaRange E.β → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (Z : ℝ → Config N), E.Solution Z → ∀ a b : ℝ, a ≤ b → b ≤ a + 1 → ∀ B : Finset (Fin N), B.card ≤ m₁ → ∀ E' : ℝ,
      (∫ u in a..b, ∑ i ∈ B, ‖charge N • ∑ i' ∈ Finset.univ.filter (fun i' => i' ∉ B), E.K N ((Z u i).1 - (Z u i').1)‖) ≤ E' →
        (∫ u in a..b, ∑ i ∈ B, ∑ i' ∈ B.filter (fun i' => i < i'),
          charge N * ‖E.K N ((Z u i).1 - (Z u i').1)‖ *
            min 1 (‖(Z u i).1 - (Z u i').1‖ + ‖(Z u i).2 - (Z u i').2‖)) ≤
          C * logScale N * ((charge N / E.ε N) + Real.sqrt ((charge N / E.ε N)) * E' + (charge N / E.ε N) * (b - a)) := by
  let k := m₁ + 1
  let D : ℝ := 24 * (24 / vr_c 8) / vr_c 8
  let C : ℝ := D * (k : ℝ) ^ 3 + D * k + 8 * (k : ℝ) ^ 2 + 1
  have h8 : (0 : ℝ) < 8 := by norm_num
  have hc := vr_c_pos h8
  have hD : 0 < D := by dsimp [D]; positivity
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hC₁ : D * (k : ℝ) ^ 3 ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ D * (k : ℝ) by positivity, show 0 ≤ 8 * (k : ℝ) ^ 2 by positivity]
  have hC₂ : D * k ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ D * (k : ℝ) ^ 3 by positivity, show 0 ≤ 8 * (k : ℝ) ^ 2 by positivity]
  have hC₃ : 8 * (k : ℝ) ^ 2 ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ D * (k : ℝ) ^ 3 by positivity, show 0 ≤ D * (k : ℝ) by positivity]
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, 2, ?_⟩
  intro E hE _ N _ hN Z hZ a b hab _ B hB E' hE'
  have hN₁ : 1 ≤ N := by omega
  have hNreal : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hq : 0 < charge N := by unfold charge; positivity
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hNreal _
  have hcut : Cutoff E.ζ := hE
  have hK : General.FlowKernel (E.K N) := omi_core_flowKernel E.ζ hcut hε
  have hKb (x : Pos) : ‖E.K N x‖ ≤ 8 / (E.ε N + ‖x‖) ^ 2 :=
    coreForce_le_softened_proof E.ζ hcut hε x
  have hBk : B.card ≤ k := hB.trans (Nat.le_succ _)
  let entry : Fin N → ℝ := fun i => if i ∈ B then a else b + 1
  have hact (u : ℝ) (hu : u ∈ Icc a b) : activeLabels entry u = B := omi_active B hu
  have hcard (u : ℝ) (hu : u ∈ Icc a b) : (activeLabels entry u).card ≤ k := by
    rw [hact u hu]
    exact hBk
  let p := charge N / E.ε N
  let s := Real.sqrt p
  let V := fun u => ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j),
    pairAcceleration (E.K N) (Z u) i j * (1 + ‖(Z u i).2 - (Z u j).2‖ / s)
  let ext := fun u => ∑ i ∈ B, ‖exteriorAcceleration (E.K N) B (Z u) i‖
  have hVeq : (∫ u in Icc a b, ∑ i ∈ activeLabels entry u, ∑ j ∈ (activeLabels entry u).filter (fun j => i < j),
        pairAcceleration (E.K N) (Z u) i j * (1 + ‖(Z u i).2 - (Z u j).2‖ / s))
      = ∫ u in a..b, V u := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc (fun u hu => by simp only [V, hact u hu])
  have hExteq : (∫ u in Icc a b, ∑ i ∈ activeLabels entry u,
        ‖exteriorAcceleration (E.K N) (activeLabels entry u) (Z u) i‖)
      = ∫ u in a..b, ext u := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc (fun u hu => by simp only [ext, hact u hu])
  have hExt : (∫ u in a..b, ext u) ≤ E' := hE'
  have hE₀ : 0 ≤ E' := (intervalIntegral.integral_nonneg_of_forall hab
    (fun u => Finset.sum_nonneg (fun i _ => norm_nonneg (exteriorAcceleration (E.K N) B (Z u) i)))).trans hExt
  have hVirial := vr_main (E.K N) hK 8 (E.ε N) h8 hε hKb hN₁ Z hZ.1 hZ.2 a b hab k hk entry hcard
  change (∫ u in Icc a b, ∑ i ∈ activeLabels entry u, ∑ j ∈ (activeLabels entry u).filter (fun j => i < j),
        pairAcceleration (E.K N) (Z u) i j * (1 + ‖(Z u i).2 - (Z u j).2‖ / s))
      ≤ D * ((k : ℝ) ^ 3 * s + k * ∫ u in Icc a b, ∑ i ∈ activeLabels entry u,
          ‖exteriorAcceleration (E.K N) (activeLabels entry u) (Z u) i‖) at hVirial
  rw [hVeq, hExteq] at hVirial
  have hV : (∫ u in a..b, V u) ≤ D * ((k : ℝ) ^ 3 * s + k * E') :=
    hVirial.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hExt (by positivity))) hD.le)
  have hp : 0 ≤ p := (div_pos hq hε).le
  have hs : 0 ≤ s := Real.sqrt_nonneg p
  have hsq : s ^ 2 = p := Real.sq_sqrt hp
  have htime : 0 ≤ b - a := sub_nonneg.mpr hab
  have hInt := omi_virial_integral E Z hZ hK hε hKb hq hab B hBk
  refine hInt.trans ?_
  change 8 * (k : ℝ) ^ 2 * p * (b - a) + s * (∫ u in a..b, V u) ≤
    C * logScale N * (p + s * E' + p * (b - a))
  calc
    _ ≤ 8 * (k : ℝ) ^ 2 * p * (b - a) + s * (D * ((k : ℝ) ^ 3 * s + k * E')) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hV hs)
    _ = D * (k : ℝ) ^ 3 * p + (D * k) * (s * E') + 8 * (k : ℝ) ^ 2 * (p * (b - a)) := by
      rw [← hsq]
      ring
    _ ≤ C * p + C * (s * E') + C * (p * (b - a)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC₁ hp)
        (mul_le_mul_of_nonneg_right hC₂ (mul_nonneg hs hE₀)))
        (mul_le_mul_of_nonneg_right hC₃ (mul_nonneg hp htime))
    _ = C * (p + s * E' + p * (b - a)) := by ring
    _ ≤ C * logScale N * (p + s * E' + p * (b - a)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (st_logScale_one hN) hC.le

#print axioms omi_bounded_set

end ChaosF.Proofs
