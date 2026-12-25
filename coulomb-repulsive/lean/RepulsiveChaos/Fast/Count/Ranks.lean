module
public import RepulsiveChaos.Fast.Count.RankThreshold
public import RepulsiveChaos.Fast.Count.RankSums

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

theorem fast_rank_profile {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s rho c τ : ℝ) (i : Fin n) (C : ℝ) (hC : 0 < C) (hell : 0 < ell p H)
    (hrank : ∀ r > 0,∀ m : ℕ,1 ≤ m →
      m ≤ (Finset.univ.filter (fun j => r ≤ activeFastDuration p a H s rho c τ i j)).card →
      r ≤ C/Real.sqrt (ell p H*m)) :
    (∑ j, activeFastDuration p a H s rho c τ i j) ≤ 2*(C/Real.sqrt (ell p H))*Real.sqrt n ∧
    (∑ j, (activeFastDuration p a H s rho c τ i j)^2) ≤
      (C/Real.sqrt (ell p H))^2*(1+Real.log n) := by
  apply rank_sum_bounds _ (fun _ => ENNReal.toReal_nonneg) (by positivity)
  intro r hr m hm hcard
  have hh := hrank r hr m hm hcard
  rw [Real.sqrt_mul hell.le] at hh
  simpa [div_div] using hh

/-- P1.7: the first two ranks are uniform in D. -/
theorem fast_ranks_core :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ H s rho c, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 0 < c → c ≤ 1 →
      ∀ τ ∈ Icc 0 (H * s), ∀ i : Fin n,
      (∀ r > 0, ∀ m : ℕ, 1 ≤ m →
        m ≤ (Finset.univ.filter (fun j => r ≤ activeFastDuration p a H s rho c τ i j)).card →
        r ≤ C / Real.sqrt (ell p H * m)) ∧
      ell p H * (∑ j, activeFastDuration p a H s rho c τ i j) ≤ C * Real.sqrt (ell p H * p.k) := by
  obtain ⟨C,hC,h⟩ := fast_rank_threshold
  refine ⟨2*C,by positivity,?_⟩
  intro n p a ha H s rho c hH hs hrho hc hc1 τ ht i
  have hh := h p a ha H s rho c hH hs hrho hc hc1 τ ht i
  have hHp := StressChord.speedScale_pos hH
  have hell : 0 < ell p H := by unfold ell; have hlam := ha.valid.2.2.2.2.2.2.2.1; positivity
  refine ⟨?_,?_⟩
  · intro r hr m hm hcard
    exact (hh r hr m hm hcard).trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · have h1 := (fast_rank_profile p a H s rho c τ i C hC hell hh).1
    have hn : (n:ℝ) ≤ p.k := by exact_mod_cast ha.count
    calc
      _ ≤ ell p H*(2*(C/Real.sqrt (ell p H))*Real.sqrt n) := mul_le_mul_of_nonneg_left h1 hell.le
      _ = 2*C*Real.sqrt (ell p H)*Real.sqrt n := by
        have hsq := Real.sq_sqrt hell.le
        have hne := (Real.sqrt_pos.mpr hell).ne'
        field_simp
        rw [hsq]
      _ ≤ 2*C*Real.sqrt (ell p H)*Real.sqrt p.k :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) (by positivity)
      _ = _ := by rw [Real.sqrt_mul hell.le]; ring

/-- P1.8: logarithmic squared rank bound. -/
theorem fast_ranks_sq (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.D = D → StressData p a →
      ∀ H s rho c, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 0 < c → c ≤ 1 →
      ∀ τ ∈ Icc 0 (H * s), ∀ i : Fin n,
      ell p H * (∑ j, (activeFastDuration p a H s rho c τ i j) ^ 2) ≤ C * logScale p.N := by
  obtain ⟨C,hC,h⟩ := fast_rank_threshold
  refine ⟨C^2*(1/Real.log 2+D),by positivity,?_⟩
  intro n p a hp ha H s rho c hH hs hrho hc hc1 τ ht i
  have hh := h p a ha H s rho c hH hs hrho hc hc1 τ ht i
  have hHp := StressChord.speedScale_pos hH
  have hell : 0 < ell p H := by unfold ell; have hlam := ha.valid.2.2.2.2.2.2.2.1; positivity
  have h2 := (fast_rank_profile p a H s rho c τ i C hC hell hh).2
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hN2 : (2:ℝ) ≤ p.N := by exact_mod_cast ha.valid.1
  have hNp : 0 < (p.N:ℝ) := by linarith
  have hk : (n:ℝ) ≤ (p.N:ℝ)^D := by
    have hcnt : (n:ℝ) ≤ p.k := by exact_mod_cast ha.count
    obtain ⟨_,_,hT,_,_,_,_,_,_,hkey,_⟩ := ha.valid
    rw [hp] at hkey
    linarith
  have hlogn : Real.log n ≤ D*Real.log (p.N:ℝ) := by
    rw [← Real.log_rpow hNp]
    exact Real.strictMonoOn_log.monotoneOn hn (by positivity : 0 < (p.N:ℝ)^D) hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (p.N:ℝ) ≤ logScale p.N := by
    unfold logScale
    exact Real.strictMonoOn_log.monotoneOn hNp (show 0 < 2*(p.N:ℝ) by positivity) (by linarith)
  have h2log : Real.log 2 ≤ logScale p.N :=
    (Real.strictMonoOn_log.monotoneOn (by norm_num) hNp hN2).trans hlog
  have hlogbd : 1+Real.log n ≤ (1/Real.log 2+D)*logScale p.N := by
    rw [add_mul]
    have h1 : 1 ≤ (1/Real.log 2)*logScale p.N := by
      rw [one_div,inv_mul_eq_div]
      exact (le_div_iff₀ hlog2).2 (by simpa using h2log)
    have h2' := mul_le_mul_of_nonneg_left hlog hD.le
    linarith
  calc
    _ ≤ ell p H*((C/Real.sqrt (ell p H))^2*(1+Real.log n)) := mul_le_mul_of_nonneg_left h2 hell.le
    _ = C^2*(1+Real.log n) := by rw [div_pow,Real.sq_sqrt hell.le]; field_simp
    _ ≤ C^2*((1/Real.log 2+D)*logScale p.N) := mul_le_mul_of_nonneg_left hlogbd (sq_nonneg _)
    _ = _ := by ring

theorem fast_ranks_checked (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      p.D=D → StressData p a → ∀ H s rho c, speedScale p H → s ∈ Icc 0 p.T →
      rho ∈ Icc (1/2:ℝ) 1 → 0 < c → c ≤ 1 →
      ∀ τ ∈ Icc 0 (H*s), ∀ i : Fin n,
      (∀ r > 0, ∀ m : ℕ, 1 ≤ m →
        m ≤ (Finset.univ.filter (fun j => r ≤ activeFastDuration p a H s rho c τ i j)).card →
        r ≤ C/Real.sqrt (ell p H*m)) ∧
      ell p H*(∑ j, activeFastDuration p a H s rho c τ i j) ≤ C*Real.sqrt (ell p H*p.k) ∧
      ell p H*(∑ j, (activeFastDuration p a H s rho c τ i j)^2) ≤ C*logScale p.N := by
  obtain ⟨C,hC,h⟩ := fast_ranks_core
  obtain ⟨C',hC',h'⟩ := fast_ranks_sq D hD
  refine ⟨max C C',hC.trans_le (le_max_left _ _),?_⟩
  intro n p a hp ha H s rho c hH hs hrho hc hc1 τ ht i
  obtain ⟨h1,h2⟩ := h p a ha H s rho c hH hs hrho hc hc1 τ ht i
  have h3 := h' p a hp ha H s rho c hH hs hrho hc hc1 τ ht i
  refine ⟨fun r hr m hm hmem => (h1 r hr m hm hmem).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)),
    h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)),?_⟩
  have hN : (2:ℝ) ≤ p.N := by exact_mod_cast ha.valid.1
  have hl : 0 ≤ logScale p.N := Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*p.N)
  exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hl)

end RepulsiveChaos
