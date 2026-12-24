module

public import RepulsiveChaos.Setting.Basic

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- An everywhere collision-free entire trajectory. No flow-existence assumption. -/
def IsEntireTrajectory {N : ℕ} (δ σ : ℝ) (Z : Config N) (γ : ℝ → Config N) : Prop :=
  γ 0 = Z ∧ (∀ t, DistinctPositions (γ t)) ∧
    ∀ t, HasDerivAt γ (field δ σ (γ t)) t

def goodInitial {N : ℕ} (δ σ : ℝ) : Set (Config N) :=
  {Z | ∃ γ : ℝ → Config N, IsEntireTrajectory δ σ Z γ}

/-- Unique on the good set (F2), identity off it. A.e. regularity and volume are proved in F1–F3. -/
noncomputable def particleFlow {N : ℕ} (δ σ : ℝ) (t : ℝ) (Z : Config N) : Config N :=
  by
    classical
    exact if h : Z ∈ goodInitial δ σ then (Classical.choose h) t else Z

noncomputable def productLaw (f : ℝ → Phase → ℝ) (t : ℝ) (N : ℕ) :
    Measure (Config N) := CoulombCutoff.productLaw f t N

noncomputable def particleLaw {N : ℕ} (δ σ : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) :
    Measure (Config N) :=
  (productLaw f 0 N).map (particleFlow δ σ t)

noncomputable def particleDensity {N : ℕ} (δ σ : ℝ) (f : ℝ → Phase → ℝ)
    (t : ℝ) (Z : Config N) : ℝ :=
  by
    classical
    exact if Z ∈ goodInitial δ σ then ∏ i, f 0 (particleFlow δ σ (-t) Z i) else 0

noncomputable def referenceDensity {N : ℕ} (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) :
    ℝ := ∏ i, f t (Z i)

noncomputable def likelihood {N : ℕ} (δ σ : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (Z : Config N) : ℝ :=
  by
    classical
    exact if Z ∈ goodInitial δ σ then
      Real.log (particleDensity δ σ f t (particleFlow δ σ t Z)) -
        Real.log (referenceDensity f t (particleFlow δ σ t Z)) else 0

noncomputable def marginal {N : ℕ} (μ : Measure (Config N)) (m : ℕ) (hm : m ≤ N) :
    Measure (Config m) := μ.map (fun Z i => Z (Fin.castLE hm i))

def likelihoodBad {N : ℕ} (δ σ T C : ℝ) (f : ℝ → Phase → ℝ) :
    Set (Config N) :=
  {Z | ∃ t ∈ Icc 0 T, C * likelihoodScale δ N < |likelihood δ σ f t Z|}

/-- F3: the density version for the actual pushforward law. The proof is in Infra.Flow.
    The version is positive and exactly transported on the common good set. -/
def DensityVersion (δ σ : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) : Prop :=
    Measurable (fun p : ℝ × Config N => particleDensity δ σ f p.1 p.2) ∧
    (∀ t, IsProbabilityMeasure (particleLaw (N := N) δ σ f t)) ∧
    (∀ t, particleLaw (N := N) δ σ f t =
      volume.withDensity (fun Z => ENNReal.ofReal (particleDensity δ σ f t Z))) ∧
    (∀ t (Z : Config N), Z ∈ goodInitial δ σ →
      particleDensity δ σ f t (particleFlow δ σ t Z) = ∏ i, f 0 (Z i))

/-- Paper I:result, half of L¹ TV and ENNReal KL per particle.
No flow, solution-existence theorem, concentration bound, or stress hypothesis is supplied. -/
def MainConclusion (δ σ T C c : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) : Prop :=
  DensityVersion δ σ f N ∧
  (productLaw f 0 N) (likelihoodBad δ σ T C f) ≤
      ENNReal.ofReal (C * Real.exp (-c * likelihoodScale δ N)) ∧
  (∀ t ∈ Icc 0 T,
    klDiv (particleLaw (N := N) δ σ f t) (productLaw f t N) /
      ENNReal.ofReal (N : ℝ) ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-5 / 6 - δ / 8))) ∧
  ∀ (m : ℕ) (hm₁ : 1 ≤ m) (hm : m ≤ N) (t : ℝ), t ∈ Icc 0 T →
    tvDist (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m) / 2 ≤
      C * Real.sqrt ((m : ℝ) * likelihoodScale δ N / N)

/-- T1: constants before the particular f and N; N=1 included. OPEN. -/
theorem repulsive_main (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ ≤ δ/1000)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < Cdata) (hc : 0 < cdata) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, 1 ≤ N → MainConclusion δ σ T C c f N := by
  sorry

/-- T2: extended core exponent (remark after I:result). OPEN. -/
theorem repulsive_main_extended (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < Cdata) (hc : 0 < cdata) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, 1 ≤ N → MainConclusion δ σ T C c f N := by
  sorry

/-- Explicit exact datum from lines 122–127, not Part A's other sample. -/
noncomputable def exampleShape (z : Phase) : ℝ :=
  Real.exp (-Real.sqrt (1 + ‖z.1‖^2 + ‖z.2‖^2))

noncomputable def exampleDensity (z : Phase) : ℝ :=
  exampleShape z / (∫ y, exampleShape y)

/-- S4: non-vacuity and nonstationarity; high regularity not assumed. OPEN. -/
theorem repulsive_example :
    ∃ T pad C c : ℝ, ∃ f : ℝ → Phase → ℝ,
      RepulsiveData T pad C c f ∧ f 0 = exampleDensity ∧
      (∃ t ∈ Ioc 0 T, ∃ z, f t z ≠ f 0 z) := by
  sorry

/-- T2: linear core can have arbitrarily long residence, as x'' = 2x. -/
theorem linear_core_residence (T : ℝ) (hT : 0 ≤ T) :
    ∃ x v : ℝ → ℝ, 0 < x 0 ∧ v 0 = 0 ∧
      (∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (2*x t) t) ∧
      ∀ t ∈ Icc 0 T, 0 < x t ∧ x t < 1 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  set s := Real.sqrt 2 with hsdef
  have hp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (s * t)) (Real.exp (s * t) * s) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul s).exp
  have hm : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-s * t)) (Real.exp (-s * t) * -s) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (-s)).exp
  set ε : ℝ := 1 / (4 * Real.exp (s * T)) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨fun t => ε * (Real.exp (s * t) + Real.exp (-s * t)),
    fun t => ε * (Real.exp (s * t) * s + Real.exp (-s * t) * -s), by simpa using hε0, by simp,
    fun t => ⟨((hp t).add (hm t)).const_mul ε, ?_⟩, fun t ht => ⟨by positivity, ?_⟩⟩
  · refine ((((hp t).mul_const s).add ((hm t).mul_const (-s))).const_mul ε).congr_deriv ?_
    linear_combination ε * (Real.exp (s * t) + Real.exp (-s * t)) * hs
  · have h1 : Real.exp (s * t) ≤ Real.exp (s * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hs0.le)
    have h2 : Real.exp (-s * t) ≤ Real.exp (s * T) :=
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg hs0.le ht.1, mul_nonneg hs0.le hT])
    calc ε * (Real.exp (s * t) + Real.exp (-s * t)) ≤ ε * (2 * Real.exp (s * T)) :=
          mul_le_mul_of_nonneg_left (by linarith) hε0.le
      _ = 1 / 2 := by rw [hε]; field_simp; norm_num
      _ < 1 := by norm_num

end RepulsiveChaos
