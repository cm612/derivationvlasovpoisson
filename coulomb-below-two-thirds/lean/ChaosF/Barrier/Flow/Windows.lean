module
public import ChaosF.Barrier.Flow.Uniform
public import ChaosF.Barrier.Flow.Tube
public import RepulsiveChaos.Infra.Flow.Good
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
namespace ChaosF.BarrierProofs
open CoulombCutoff ChaosF MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

noncomputable def bf_eta (n : ℕ) : ℝ := 1/(2:ℝ)^(n+1)

theorem bf_eta_pos (n : ℕ) : 0<bf_eta n := by unfold bf_eta;positivity

theorem bf_eta_le_one (n : ℕ) : bf_eta n≤1 := by
  unfold bf_eta
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))

theorem bf_eta_antitone : Antitone bf_eta := by
  intro n n' h
  unfold bf_eta
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ h))

theorem bf_eta_tendsto_zero : Tendsto bf_eta atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (by norm_num)).const_mul (1/2:ℝ)
  convert h using 1
  · funext n;unfold bf_eta
    rw [pow_succ,div_mul_eq_div_div,div_eq_mul_inv (a:=1),one_div,inv_pow];ring
  · simp

structure BFFamily {N : ℕ} (k : ℝ→ℝ) (Φ : ℕ→ℝ→Config N→Config N) : Prop where
  sol : ∀ n,IsFlow (particleField (bf_regKernel k (bf_eta n))) (Φ n)
  cont : ∀ n,Continuous (fun p : ℝ×Config N=>Φ n p.1 p.2)
  grp : ∀ n s t Z,Φ n s (Φ n t Z)=Φ n (s+t) Z
  mp : ∀ n t,MeasurePreserving (Φ n t) volume volume

theorem bf_family_exists (K : Pos→Pos) (k : ℝ→ℝ) (hk0 : ∀ r,0≤k r) (hk : ∀ x,K x=k ‖x‖ • x)
    (hK : General.FlowKernel K) (N : ℕ) :
    ∃ Φ : ℕ→ℝ→Config N→Config N,BFFamily k Φ := by
  choose Φ hΦ using (fun n=>bf_regular_flow_exists K k hk0 hk hK (bf_eta n) (bf_eta_pos n) N)
  exact ⟨Φ,fun n=>(hΦ n).1,fun n=>(hΦ n).2.1,fun n=>(hΦ n).2.2.1,fun n=>(hΦ n).2.2.2⟩

def bf_safe {N : ℕ} (Φ : ℕ→ℝ→Config N→Config N) (m n : ℕ) (Z : Config N) : Prop :=
  ∀ t∈Icc (-(m:ℝ)) m,∀ i j : Fin N,i≠j→bf_eta n<‖(Φ n t Z i).1-(Φ n t Z j).1‖

theorem bf_safe_meas {N : ℕ} {k : ℝ→ℝ} {Φ : ℕ→ℝ→Config N→Config N} (hΦ : BFFamily k Φ)
    (m n : ℕ) : MeasurableSet {Z | bf_safe Φ m n Z} := by
  have he : {Z | bf_safe Φ m n Z}=(bf_badWindow (Φ n) (bf_eta n) m)ᶜ := by
    ext Z
    simp only [bf_safe,bf_badWindow,mem_setOf_eq,mem_compl_iff]
    push_neg
    rfl
  rw [he]
  exact (bf_badWindow_measurable _ _ _ (hΦ.cont n)).compl

theorem bf_distinct_ae (N : ℕ) : ∀ᵐ Z : Config N ∂(volume : Measure (Config N)),DistinctPositions Z := by
  classical
  cases N with
  | zero => exact Filter.Eventually.of_forall fun _ i=>Fin.elim0 i
  | succ n =>
    let B (R : ℕ) (i j : Fin (n+1)) : Set (Config (n+1)) :=
      if i≠j then bf_pairTube R 0 i j else ∅
    have hB (R : ℕ) (i j : Fin (n+1)) : volume (B R i j)=0 := by
      by_cases hij : i≠j
      · obtain ⟨C,hC,hpair⟩ := bf_pairTube_bound (n:=n) R
        have h := hpair 0 le_rfl i j hij
        have h0 : volume (bf_pairTube (N:=n+1) R 0 i j)≤0 := by simpa using h
        simpa [B,hij] using le_antisymm h0 bot_le
      · simp [B,not_ne_iff.mp hij]
    have hz : volume (⋃ R : ℕ,⋃ i : Fin (n+1),⋃ j : Fin (n+1), B R i j)=0 :=
      measure_iUnion_null fun R=>measure_iUnion_null fun i=>measure_iUnion_null fun j=>hB R i j
    apply ae_iff.mpr
    refine le_antisymm ((measure_mono ?_).trans_eq hz) bot_le
    intro Z hZ
    obtain ⟨R,hR⟩ := exists_nat_ge ‖Z‖
    have hn : ¬DistinctPositions Z := hZ
    unfold DistinctPositions at hn
    push_neg at hn
    obtain ⟨i,j,hij,he⟩ := hn
    exact mem_iUnion.mpr ⟨R,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,by simp [B,hij,bf_pairTube,hR,he]⟩⟩⟩

/-- For each fixed bounded initial box separated by δ, the exceptional tubes are
summable. Exhaust distinct configurations by countably many such boxes. -/
theorem bf_safe_ae (K : Pos→Pos) (k : ℝ→ℝ) (hk0 : ∀ r,0≤k r) (hk : ∀ x,K x=k ‖x‖ • x)
    (hK : General.FlowKernel K) (N : ℕ) (hN : 1≤N) (Φ : ℕ→ℝ→Config N→Config N) (hΦ : BFFamily k Φ)
    (m : ℕ) :
    ∀ᵐ Z : Config N ∂(volume : Measure (Config N)),∃ n₀ : ℕ,∀ n≥n₀,bf_safe Φ m n Z := by
  classical
  let A (R d : ℕ) : Set (Config N) :=
    {Z | ‖Z‖≤R ∧ ∀ i j : Fin N,i≠j→bf_eta d≤‖(Z i).1-(Z j).1‖}
  let S (R d n : ℕ) : Set (Config N) := if d≤n then A R d ∩ bf_badWindow (Φ n) (bf_eta n) m else ∅
  have hsum (R d : ℕ) : (∑' n,volume (S R d n))≠⊤ := by
    obtain ⟨B,hB,hbounds⟩ := bf_uniform_flow_bounds K k hk0 hk hK N hN (bf_eta d) R m
      (bf_eta_pos d) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    obtain ⟨C,hC,htube⟩ := bf_tube_bound (N:=N) m B (Nat.cast_nonneg _) hB
    have hs : Summable (fun n : ℕ=>C*(1/4:ℝ)^n) :=
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/4) (by norm_num)).mul_left C
    apply ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
    apply ENNReal.tsum_le_tsum
    intro n
    by_cases hdn : d≤n
    · rw [show S R d n=A R d∩bf_badWindow (Φ n) (bf_eta n) m from if_pos hdn]
      have hb : bf_eta n≤min (bf_eta d) 1 := le_min (bf_eta_antitone hdn) (bf_eta_le_one n)
      refine (htube (bf_eta n) (bf_eta_pos n) (bf_eta_le_one n) _ (Φ n) (hΦ.sol n) (hΦ.mp n) (A R d) ?_).trans ?_
      · intro Z hZ t ht i
        exact hbounds _ (bf_eta_pos n) hb _ (hΦ.sol n) Z (fun j=>
          ⟨(norm_fst_le (Z j)).trans ((norm_le_pi_norm Z j).trans hZ.1),
          (norm_snd_le (Z j)).trans ((norm_le_pi_norm Z j).trans hZ.1)⟩) hZ.2 t (abs_le.mpr ht) i
      · apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ hC
        have he : bf_eta n≤(1/2:ℝ)^n := by
          unfold bf_eta
          rw [pow_succ,div_mul_eq_div_div]
          calc _≤1/(2:ℝ)^n := div_le_self (by positivity) (by norm_num)
            _=_ := by rw [one_div,div_pow,one_pow,inv_eq_one_div]
        calc (bf_eta n)^2≤((1/2:ℝ)^n)^2 := pow_le_pow_left₀ (bf_eta_pos n).le he _
          _=(1/4:ℝ)^n := by rw [←pow_mul,mul_comm,pow_mul];norm_num
    · simp [S,hdn]
  have hae : ∀ᵐ Z : Config N ∂(volume : Measure (Config N)),∀ R d : ℕ,∀ᶠ n in atTop,Z∉S R d n :=
    ae_all_iff.mpr fun R=>ae_all_iff.mpr fun d=>ae_eventually_notMem (hsum R d)
  filter_upwards [hae,bf_distinct_ae N] with Z hZ hdst
  obtain ⟨R,hR⟩ := exists_nat_ge ‖Z‖
  have hsep (i j : Fin N) : ∀ᶠ d in atTop,i≠j→bf_eta d≤‖(Z i).1-(Z j).1‖ := by
    by_cases hij : i=j
    · exact Eventually.of_forall fun _ h=>(h hij).elim
    · have hpos : 0<‖(Z i).1-(Z j).1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdst i j hij))
      exact ((bf_eta_tendsto_zero.eventually_lt_const hpos)).mono fun _ h _=>h.le
  have hseps : ∀ᶠ d in atTop,∀ i j : Fin N,i≠j→bf_eta d≤‖(Z i).1-(Z j).1‖ :=
    eventually_all.mpr fun i=>eventually_all.mpr fun j=>hsep i j
  obtain ⟨d,hd⟩ := eventually_atTop.mp hseps
  have ha : Z∈A R d := ⟨hR,hd d le_rfl⟩
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (hZ R d)
  refine ⟨max n₀ d,fun n hn t ht i j hij=>?_⟩
  by_contra! h
  apply hn₀ n ((le_max_left _ _).trans hn)
  rw [show S R d n=A R d∩bf_badWindow (Φ n) (bf_eta n) m from if_pos ((le_max_right _ _).trans hn)]
  exact ⟨ha,t,ht,i,j,hij,h⟩

end ChaosF.BarrierProofs
