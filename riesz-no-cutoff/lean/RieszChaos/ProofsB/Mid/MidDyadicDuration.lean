module

public import RieszChaos.ProofsB.Mid.MidShellDuration

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Dyadic summation of the active residence bound at a singularity of
order p>1, with an explicit geometric constant and the precise power
c^(1-p). Applies both to the kernel and its spatial derivative. -/
theorem mid_dyadic_active_integral {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ L₀ : ℝ,0<L₀ ∧ ∀ s∈profileTimeInterval T,∀ L : ℝ,0≤L→L≤L₀→s+L≤T+1→
      ∀ z z' : Phase,∀ c ν M p : ℝ,0<c→0<ν→0≤M→1<p→
      ∀ b : ℕ→ℝ→ℝ≥0∞,
      (∀ n, AEMeasurable (b n) volume) →
      (∀ n u, b n u ≤ ({u : ℝ|u∈Icc 0 L ∧
        ‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖≤c*2^n ∧
        ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖} : Set ℝ).indicator
          (fun _=>ENNReal.ofReal (M*(c*2^n)^(-p))) u) →
      ∫⁻ u, ∑' n, b n u ≤ ENNReal.ofReal ((10*M*c^(1-p)/ν)/(1-(2:ℝ)^(1-p))) := by
  obtain ⟨L₀,hL₀,H⟩ := mid_active_shell_integral hbase hframe
  refine ⟨L₀,hL₀,?_⟩
  intro s hs L hL hLL₀ htime z z' c ν M p hc hν hM hp b hm hb
  let K := 10*M*c^(1-p)/ν
  let q : ℝ := 2^(1-p)
  have hK : 0≤K := by unfold K; positivity
  have hq : 0≤q := by unfold q; positivity
  have hq1 : q<1 := by
    unfold q
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hcalc (n : ℕ) : M*(c*2^n)^(-p)*(10*(c*2^n)/ν)=K*q^n := by
    have hr : 0<c*2^n := by positivity
    have hrp : (c*2^n)^(-p)*(c*2^n)=(c*2^n)^(1-p) := by
      calc
        _ = (c*2^n)^(-p)*(c*2^n)^(1:ℝ) := by rw [Real.rpow_one]
        _ = (c*2^n)^((-p)+1) := (Real.rpow_add hr _ _).symm
        _ = _ := by congr 1; ring
    calc
      _ = 10*M*((c*2^n)^(-p)*(c*2^n))/ν := by ring
      _ = 10*M*(c*2^n)^(1-p)/ν := by rw [hrp]
      _ = K*q^n := by
        rw [Real.mul_rpow hc.le (by positivity), ←Real.rpow_natCast_mul (by norm_num : 0≤(2:ℝ)),
          mul_comm (n:ℝ) (1-p), Real.rpow_mul (by norm_num : 0≤(2:ℝ)), Real.rpow_natCast]
        unfold K q
        ring
  rw [lintegral_tsum hm]
  calc
    _ ≤ ∑' n, ENNReal.ofReal (K*q^n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [←hcalc]
      exact H s hs L hL hLL₀ htime z z' (c*2^n) ν (M*(c*2^n)^(-p))
        (by positivity) hν (by positivity) (b n) (hb n)
    _ = ENNReal.ofReal (∑' n, K*q^n) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity)
        ((summable_geometric_of_lt_one hq hq1).mul_left K)).symm
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq1]
      unfold K q
      simp only [div_eq_mul_inv]

end RieszChaos.ProofsB
