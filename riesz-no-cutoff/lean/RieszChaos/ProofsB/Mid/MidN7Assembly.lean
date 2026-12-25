module

public import RieszChaos.ProofsB.Mid.MidN7IJK
public import RieszChaos.Estimates.MidScaleBasic

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- The seven physical columns (one repeated for ij and jk). -/
noncomputable def midN7Table (sc : MidScales) (N : ℕ) (S : Finset (Fin 4)) : ℝ :=
  if S=∅ then midC2 sc N*midM2 sc N
  else if S={0} then sc.L N^2*sc.B N^sc.d*midG sc N+midX sc N*midM2 sc N
  else if S={2} then midX sc N*midM2 sc N
  else if S={0,2} then midX sc N*midM1 sc N
  else if S={1} then midC2 sc N*midD sc N
  else if S={0,1,2} then midX sc N*midD sc N
  else midC1 sc N*midD sc N

/-- N7 projection-table assembly with the exact scale mid2Second.
All eight analytic projections enter on the original four-mark law;
the number of marks only affects a universal constant. -/
theorem mid_N7_of_rows {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0<N)
    (sc : MidScales) (hh : 0<sc.h N) (hr : 0<sc.r N) (hL : 0<sc.L N) (hB : 0<sc.B N) (he : 0<sc.e N)
    (V : (Fin 4→Phase)→ℝ) (hV : MidRegular V)
    (hc : midP μ 3 V=0) {C : ℝ} (hC : 0≤C)
    (hrows : ∀ S ∈ ({0,1,2} : Finset (Fin 4)).powerset,
      (∫ z,midRaw μ S V [0,1,2] z^2 ∂(Measure.pi fun _ : Fin 4=>μ)) ≤
      (C*(midKappa sc N/(N:ℝ))*midN7Table sc N S)^2) :
    ∫ Z : Fin N→Phase,((((N:ℝ)^2)⁻¹)*(∑ p : Fin 4→Fin N,beTuple V p Z))^2
      ∂(Measure.pi fun _ : Fin N=>μ) ≤ 768*(C*mid2Second sc N)^2 := by
  classical
  let S : Finset (Finset (Fin 4)) := ({0,1,2} : Finset (Fin 4)).powerset
  let W (s : Finset (Fin 4)) := Real.sqrt (N:ℝ)^s.card*(C*(midKappa sc N/(N:ℝ))*midN7Table sc N s)
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hcard : S.card=8 := by decide
  have hslist : ([0,1,2] : List (Fin 4)).toFinset=({0,1,2} : Finset (Fin 4)) := by decide
  have hcen (a : Fin 4) : a∉([0,1,2] : List (Fin 4)) → midP μ a V=0 := by
    fin_cases a <;> simp_all
  have H := mid_projection_general (μ:=μ) (N:=N) V hV ([0,1,2] : List (Fin 4)) (by decide) hcen
  rw [hslist] at H
  change _≤(S.card:ℝ)*(Nat.factorial 4:ℝ)*∑ s∈S,(N:ℝ)^(4+s.card)*_ at H
  have H' := mul_le_mul_of_nonneg_left H (sq_nonneg (((N:ℝ)^2)⁻¹))
  simp_rw [mul_pow,integral_const_mul]
  refine H'.trans ?_
  have hW0 (s : Finset (Fin 4)) : 0≤W s := by
    unfold W midN7Table
    split_ifs <;> simp only [midC1,midC2,midM1,midM2,midD,midG,midX,midKappa] <;> positivity
  have hweighted (s : Finset (Fin 4)) (hs : s∈S) :
      (((N:ℝ)^2)⁻¹)^2*((N:ℝ)^(4+s.card)*
       (∫ z,midRaw μ s V [0,1,2] z^2 ∂(Measure.pi fun _ : Fin 4=>μ)))≤W s^2 := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hrows s hs) (by positivity)) (sq_nonneg _) |>.trans_eq ?_
    unfold W
    have hp : (Real.sqrt (N:ℝ)^s.card)^2=(N:ℝ)^s.card := by
      rw [←pow_mul,Nat.mul_comm s.card 2,pow_mul,Real.sq_sqrt hn.le]
    rw [show (Real.sqrt (N:ℝ)^s.card*(C*(midKappa sc N/(N:ℝ))*midN7Table sc N s))^2 = (N:ℝ)^s.card*(C*(midKappa sc N/(N:ℝ))*midN7Table sc N s)^2 by rw [mul_pow,hp]]
    rw [pow_add]
    field_simp
  have hweightSum := Finset.sum_le_sum hweighted
  have hP : 0≤(S.card:ℝ)*(Nat.factorial 4:ℝ) := by positivity
  have hsum := Finset.sum_sq_le_sq_sum_of_nonneg (s:=S) (f:=W) (fun s _=>hW0 s)
  calc
    _ = (S.card:ℝ)*(Nat.factorial 4:ℝ)*∑ s∈S,(((N:ℝ)^2)⁻¹)^2*((N:ℝ)^(4+s.card)*
       (∫ z,midRaw μ s V [0,1,2] z^2 ∂(Measure.pi fun _ : Fin 4=>μ))) := by
      simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s hs; ring
    _ ≤ (S.card:ℝ)*(Nat.factorial 4:ℝ)*∑ s∈S,W s^2 :=
      mul_le_mul_of_nonneg_left hweightSum hP
    _ ≤ (S.card:ℝ)*(Nat.factorial 4:ℝ)*(∑ s∈S,W s)^2 :=
      mul_le_mul_of_nonneg_left hsum hP
    _ ≤ _ := by
      have hsets : S={∅,{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}} := by decide
      have hw : (∑ s∈S,W s)≤2*C*mid2Second sc N := by
        rw [hsets]
        have hpow : (N:ℝ)^((3:ℝ)/2)=Real.sqrt (N:ℝ)^3 := by
          rw [←Real.rpow_natCast,Real.sqrt_eq_rpow,←Real.rpow_mul hn.le]
          norm_num
        unfold mid2Second
        rw [hpow]
        simp (disch := decide) [W,midN7Table,Finset.sum_insert,Finset.card_insert_of_notMem]
        rw [Real.sq_sqrt hn.le]
        simp only [if_neg (show ({1} : Finset (Fin 4)) ≠ {0,2} by decide),
          if_neg (show ({0,1} : Finset (Fin 4)) ≠ {0} by decide),
          if_neg (show ({0,1} : Finset (Fin 4)) ≠ {2} by decide),
          if_neg (show ({0,1} : Finset (Fin 4)) ≠ {0,2} by decide),
          if_neg (show ({0,1} : Finset (Fin 4)) ≠ {0,1,2} by decide),
          if_neg (show ({0,2} : Finset (Fin 4)) ≠ {0} by decide),
          if_neg (show ({1,2} : Finset (Fin 4)) ≠ {0} by decide),
          if_neg (show ({1,2} : Finset (Fin 4)) ≠ {0,2} by decide),
          if_neg (show ({1,2} : Finset (Fin 4)) ≠ {1} by decide),
          if_neg (show ({1,2} : Finset (Fin 4)) ≠ {0,1,2} by decide),
          if_neg (show ({0,1,2} : Finset (Fin 4)) ≠ {0} by decide),
          if_neg (show ({0,1,2} : Finset (Fin 4)) ≠ {2} by decide),
          if_neg (show ({0,1,2} : Finset (Fin 4)) ≠ {0,2} by decide),
          if_neg (show ({0,1,2} : Finset (Fin 4)) ≠ {1} by decide)]
        apply le_of_sub_nonneg
        have Hpos : 0≤ C*(midKappa sc N/(N:ℝ))*(midC2 sc N*midM2 sc N+Real.sqrt (N:ℝ)*(sc.L N^2*sc.B N^sc.d*midG sc N+midC2 sc N*midD sc N)+(N:ℝ)*(midX sc N*midM1 sc N)+Real.sqrt (N:ℝ)^3*midX sc N*midD sc N) := by
          simp only [midC1,midC2,midM1,midM2,midD,midG,midX,midKappa]
          positivity
        convert Hpos using 1
        ring
      rw [hcard]
      norm_num
      have Hs := pow_le_pow_left₀ (Finset.sum_nonneg (fun s _=>hW0 s)) hw 2
      nlinarith only [Hs]

end RieszChaos.ProofsB
