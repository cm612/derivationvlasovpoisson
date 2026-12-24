module
public import ChaosF.Section4.Proofs.TubeBatch
public import ChaosF.Section6.Proofs.CoarseScales

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem tube_factorial_exponential (X c : ℝ) (hX : 0 ≤ X) (s : ℕ) (hs : 0 < s)
    (hsmall : X*Real.exp (c+1) ≤ s) :
    X^s/(s.factorial:ℝ) ≤ Real.exp (-c*s) := by
  have hspos : (0:ℝ) < s := by exact_mod_cast hs
  have hfpos : (0:ℝ) < s.factorial := by positivity
  have hspow : (0:ℝ) < (s:ℝ)^s := by positivity
  have key : Real.exp (-c) * Real.exp (c+1)=Real.exp 1 := by rw [←Real.exp_add]; congr 1; ring
  have hXe : X*Real.exp 1/s ≤ Real.exp (-c) := by
    rw [div_le_iff₀ hspos]
    have h := mul_le_mul_of_nonneg_left hsmall (Real.exp_pos (-c)).le
    rw [show Real.exp (-c)*(X*Real.exp (c+1))=X*Real.exp 1 by rw [show Real.exp (-c)*(X*Real.exp (c+1))=X*(Real.exp (-c)*Real.exp (c+1)) by ring,key]] at h
    exact h
  have h1 : (s:ℝ)^s/(s.factorial:ℝ) ≤ Real.exp s := Real.pow_div_factorial_le_exp _ hspos.le s
  have h2 : 1/(s.factorial:ℝ) ≤ Real.exp s/(s:ℝ)^s := by
    rw [div_le_div_iff₀ hfpos hspow]
    simpa using (div_le_iff₀ hfpos).mp h1
  calc
    _ = X^s*(1/(s.factorial:ℝ)) := by ring
    _ ≤ X^s*(Real.exp s/(s:ℝ)^s) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hX _)
    _ = (X*Real.exp 1/s)^s := by rw [show Real.exp (s:ℝ)=Real.exp 1^s by rw [←Real.exp_natCast_mul,mul_one],div_pow,mul_pow]; ring
    _ ≤ (Real.exp (-c))^s := pow_le_pow_left₀ (by positivity) hXe _
    _ = _ := by rw [←Real.exp_natCast_mul]; congr 1; ring

set_option maxHeartbeats 600000 in
/-- Finite family of tests of equal probability upper bound. Delete at
most p labels to make all counts O((k L + exp(a+2) N q)).
The event fails with probability at most exp(-a p). -/
theorem tube_selection {α : Type*} [DecidableEq α] (g0 : α) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 2 ≤ N) (a : ℝ) (ha : 0 < a) (k : ℕ)
    (G : Finset α) (hG : (G.card:ℝ) ≤ (N:ℝ)^k) (E : α → Set Phase)
    (q : ℝ) (hq : 0 ≤ q) (hE : ∀ g : α, μ (E g) ≤ ENNReal.ofReal q)
    (hEm : ∀ g∈G, MeasurableSet (E g)) :
    ∃ H : Set (Config N), SampleGood a 1 (Measure.pi (fun _ : Fin N => μ)) H ∧
      ∀ Z∈H, ∃ D : Finset (Fin N), (D.card:ℝ) ≤ likelihoodScale N ∧ ∀ g∈G,
      ((univ.filter fun i => i∉D ∧ Z i∈E g).card:ℝ) ≤ (k:ℝ)*logScale N+Real.exp (a+2)*(N:ℝ)*q+2 := by
  classical
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hL : 1 ≤ logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
  let s := ⌈(k:ℝ)*logScale N+Real.exp (a+2)*(N:ℝ)*q⌉₊+1
  have hs : 0 < s := by unfold s; omega
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hbase : 0 ≤ (k:ℝ)*logScale N+Real.exp (a+2)*(N:ℝ)*q := by positivity
  have hs₁ : (k:ℝ)*logScale N+Real.exp (a+2)*(N:ℝ)*q ≤ s := by
    have hh := Nat.le_ceil ((k:ℝ)*logScale N+Real.exp (a+2)*(N:ℝ)*q)
    dsimp [s]; push_cast; linarith
  have hs₂ : (s:ℝ) ≤ (k:ℝ)*logScale N+Real.exp (a+2)*(N:ℝ)*q+2 := by
    have hh := Nat.ceil_lt_add_one hbase
    dsimp [s]; push_cast; linarith
  let m := ⌈likelihoodScale N/(s:ℝ)⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (div_pos hp hsR)
  have hms : likelihoodScale N ≤ (m:ℝ)*s :=
    (div_le_iff₀ hsR).mp (Nat.le_ceil _)
  have hm' : ((m-1:ℕ):ℝ)*s ≤ likelihoodScale N := by
    have h := Nat.ceil_lt_add_one (div_nonneg hp.le hsR.le)
    change (m:ℝ) < likelihoodScale N/s+1 at h
    rw [Nat.cast_sub (by omega)]
    have hh : (m:ℝ)-1 ≤ likelihoodScale N/s := by linarith
    simpa only [Nat.cast_one] using (le_div_iff₀ hsR).mp hh
  let Bad : Set (Config N) := {Z | ∃ batches : Finset (Finset (Fin N)), batches.card=m ∧
    (∀ S∈batches, S.card=s ∧ ∃ g∈G,∀ i∈S,Z i∈E g) ∧ (batches : Set (Finset (Fin N))).PairwiseDisjoint id}
  have hGexp : (G.card:ℝ) ≤ Real.exp (s:ℝ) := by
    have hexp : Real.exp (logScale N)=2*N := by unfold logScale RepulsiveChaos.logScale; exact Real.exp_log (by positivity)
    calc
      _ ≤ (N:ℝ)^k := hG
      _ ≤ (2*(N:ℝ))^k := pow_le_pow_left₀ hn.le (by linarith) _
      _ = Real.exp ((k:ℝ)*logScale N) := by rw [←hexp,←Real.exp_natCast_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (le_trans (le_add_of_nonneg_right (by positivity)) hs₁)
  have hfac := tube_factorial_exponential ((N:ℝ)*q) (a+1) (by positivity) s hs
    (show (N:ℝ)*q*Real.exp (a+1+1) ≤ s by
      rw [show a+1+1=a+2 by ring]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (show 0 ≤ logScale N by linarith)])
  let X := ((N:ℝ)^s/(s.factorial:ℝ))*(G.card:ℝ)*q^s
  have hX : X ≤ Real.exp (-a*s) := by
    calc
      _ = (G.card:ℝ)*(((N:ℝ)*q)^s/(s.factorial:ℝ)) := by unfold X; rw [mul_pow]; ring
      _ ≤ Real.exp s*Real.exp (-(a+1)*s) := mul_le_mul hGexp hfac (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add]; congr 1; ring
  have hbad : (Measure.pi fun _ : Fin N => μ) Bad ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
    refine (tube_batch_bad_le g0 μ N s m G E q hq hE).trans (ENNReal.ofReal_le_ofReal ?_)
    change X^m ≤ _
    calc
      _ ≤ Real.exp (-a*s)^m := pow_le_pow_left₀ (by unfold X; positivity) hX _
      _ = Real.exp (-a*((m:ℝ)*s)) := by rw [←Real.exp_natCast_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  refine ⟨Badᶜ,⟨(tube_batch_bad_meas N s m G E hEm).compl,?_⟩,?_⟩
  · simpa only [compl_compl,one_mul] using hbad
  intro Z hZ
  obtain ⟨D,hD,hcounts⟩ := tube_batches_omit Z G E s m (by omega) hZ
  refine ⟨D,?_,?_⟩
  · have hh : (D.card:ℝ) ≤ ((m-1:ℕ):ℝ)*s := by exact_mod_cast hD
    exact hh.trans hm'
  · intro g hg
    exact ((Nat.cast_le.mpr (hcounts g hg).le).trans hs₂)
end ChaosF.Proofs
