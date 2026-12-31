module

public import RieszChaos.ProofsB.Cut.PathH0tKernel
public import RieszChaos.ProofsB.Cut.PathH0tMixMoment
public import RieszChaos.ProofsB.Cut.MovingOrdinary

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter

/-- A power of the configuration norm is controlled by a finite sum
of mark powers. -/
theorem cut_path_config_mark_bound {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (Z : Config N) :
    (1+‖Z‖)^k ≤ (2:ℝ)^k*(N:ℝ)^k*(∑ l, japaneseBracket (Z l)^k) := by
  let j (l : Fin N) := japaneseBracket (Z l)
  have hJ (l) : 1 ≤ j l := one_le_japaneseBracket _
  have hj (l) : 0 ≤ j l := zero_le_one.trans (hJ l)
  have hsum : 1 ≤ ∑ l, j l := (hJ ⟨0,Nat.zero_lt_of_lt hN⟩).trans
    (Finset.single_le_sum (fun l _ => hj l) (Finset.mem_univ _))
  have hZ : ‖Z‖ ≤ ∑ l, j l := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hsum)).2
    intro l
    change max ‖(Z l).1‖ ‖(Z l).2‖ ≤ _
    have h₁ : ‖(Z l).1‖ ≤ j l := by
      unfold j
      rw [← sq_le_sq₀ (norm_nonneg _) (japaneseBracket_pos _).le,japaneseBracket_sq]
      unfold phaseNormSq
      nlinarith [sq_nonneg ‖(Z l).2‖]
    have h₂ : ‖(Z l).2‖ ≤ j l := by
      unfold j
      rw [← sq_le_sq₀ (norm_nonneg _) (japaneseBracket_pos _).le,japaneseBracket_sq]
      unfold phaseNormSq
      nlinarith [sq_nonneg ‖(Z l).1‖]
    exact (max_le h₁ h₂).trans
      (Finset.single_le_sum (fun l _ => hj l) (Finset.mem_univ l))
  have hstep : 1+‖Z‖ ≤ 2*(∑ l, j l) := by linarith
  cases k with
  | zero =>
    have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
    simpa [j,nsmul_eq_mul] using hn
  | succ k =>
    have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
    have ht : (∑ l, j l)^(k+1) ≤ (N:ℝ)^k * ∑ l, j l^(k+1) := by
      simpa only [Finset.card_univ,Fintype.card_fin] using
        (pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := j) (fun l _ => hj l) k)
    calc
      _ ≤ (2*(∑ l, j l))^(k+1) := pow_le_pow_left₀ (by positivity) hstep _
      _ ≤ (2:ℝ)^(k+1)*((N:ℝ)^k * ∑ l, j l^(k+1)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ _ := by
        unfold j
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (Nat.le_succ k))
          (Finset.sum_nonneg fun _ _ => pow_nonneg (japaneseBracket_pos _).le _)

/-- For the untruncated law, the h0t transport jet has all of its
required slice and time-mean integrability once the fixed-N spatial
symbol jet is supplied. This estimate uses no transport-cost bound. -/
theorem cut_path_transport_ready (D : CutTrial) (hf : cut_flow_smooth D)
    (hbase : cut_path_independent_jet_at D) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (ha : cut_moving_symbol D N) (hscore : cut_path_score_jet_at D N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) {i j : Fin N} (hij : i ≠ j) :
    let μ := productLaw (D.F N) s N
    let h := signH D.row N
    let Q := cut_asm_transport_jet D n s i j
    (∀ u ∈ Ioc 0 h, Integrable (Q u) μ) ∧
    IntervalIntegrable (fun u => ∫ Z, |Q u Z| ∂μ) volume 0 h := by
  obtain ⟨k,C,hC,HC⟩ := cut_path_moving_raw_jet_bound D hf hbase n hN ha
    (cut_path_kernel_jet D hN ha hscore) i j
  let L := C*((2:ℝ)^k*(N:ℝ)^k)
  let B (Z : Config N) := L*∑ l, japaneseBracket (Z l)^k
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hB (Z) : 0 ≤ B Z := mul_nonneg hL
    (Finset.sum_nonneg (fun _ _ => pow_nonneg (japaneseBracket_pos _).le _))
  have hI : Integrable (fun Z => B Z * (1+‖RieszChaos.rieszParticleField D.α Z‖))
      (productLaw (D.F N) s N) := by
    rcases D.regime with ⟨hF,hf',_⟩|⟨hm,_⟩
    · exact cut_path_h0t_mark_newton_ordinary D hf' hF hN s hs k hL
    · exact cut_path_h0t_mark_newton_mixture D hm hN s hs k hL
  refine cut_path_transport_slices D hf n hN ha s hs hij hB hI (fun u hu Z => ?_)
  exact (HC s hs u hu Z).trans ((mul_le_mul_of_nonneg_left
    (cut_path_config_mark_bound hN k Z) hC).trans_eq (by unfold B L; ring))

theorem cut_path_transport_ready_joint (D : CutTrial) (hf : cut_flow_smooth D)
    (hbase : cut_path_independent_jet_at D) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (ha : cut_moving_symbol D N) (hscore : cut_path_score_jet_at D N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) {i j : Fin N} (hij : i ≠ j) :
    let μ := productLaw (D.F N) s N
    let h := signH D.row N
    Integrable (Function.uncurry (cut_asm_transport_jet D n s i j))
      ((volume.restrict (Ioc 0 h)).prod μ) := by
  obtain ⟨hSlice,hMean⟩ := cut_path_transport_ready D hf hbase n hN ha hscore s hs hij
  exact cut_asm_transport_joint D hf n hN ha s hs hij hSlice hMean

end RieszChaos.ProofsB
