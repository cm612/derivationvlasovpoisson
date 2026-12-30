module
public import RieszChaos.ProofsB.InfoData.VariantFiniteEffective
public import Mathlib.Order.Filter.AtTopBot.Archimedean

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set Finset
open scoped Topology

/-- A quantitative number of geometrically separated crossing radii survives all three
restrictions: the mesoscopic mesh, the cutoff, and the approach to
the Coulomb exponent. The rate c is chosen before the fixed geometric
constants Cmesh, Ccut and the initial scale j0. -/
theorem w1_variant_retained_geometric_scales (q b B c₀ : ℝ) (hq : 1<q) (hb : 0<b) (hB : 0<B) (hc₀ : 0<c₀) :
    ∃ c : ℝ,0<c ∧ ∀ (Cmesh Ccut : ℝ) (hmesh : 0<Cmesh) (hcut : 0<Ccut)
      (α ρ logm : ℕ→ℝ),
      (∀ N≥2,1<α N ∧ α N≤2) →
      (∀ N≥2,0≤ρ N ∧ ρ N≤(N:ℝ)^(-b)) →
      (∀ N≥2,2-α N≤B/Real.log (N:ℝ)) →
      (∀ᶠ N : ℕ in atTop,c₀*Real.log (N:ℝ)≤logm N) →
      ∀ j₀ : ℕ,∀ᶠ N : ℕ in atTop,
        ∃ J : ℕ, j₀≤J ∧ c*Real.log (N:ℝ)≤(J-j₀+1:ℕ) ∧
        ∀ j∈Finset.Icc j₀ J,
          let r := Real.exp (-(j:ℝ)*Real.log q)
          Cmesh*Real.exp (-logm N)≤r ∧ Ccut*ρ N≤r ∧
          (2-α N)*Real.log (1/r)≤1 ∧ Real.exp (-2)≤r^(4-2*α N) := by
  let d := min (c₀/2) (min (b/2) (1/(2*B)))
  have hd : 0<d := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hd₁ : d≤c₀/2 := min_le_left _ _
  have hd₂ : d≤b/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ : d≤1/(2*B) := (min_le_right _ _).trans (min_le_right _ _)
  have hℓ : 0<Real.log q := Real.log_pos hq
  let c := d/(2*Real.log q)
  have hc : 0<c := by unfold c; positivity
  have hd_eq : 2*c*Real.log q=d := by unfold c; field_simp
  refine ⟨c,hc,?_⟩
  intro Cmesh Ccut hmesh hcut α ρ logm hα hρ hαb hm j₀
  have hlog : Tendsto (fun N : ℕ=>Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmesh' : ∀ᶠ N : ℕ in atTop,Real.log Cmesh≤(c₀/2)*Real.log (N:ℝ) := by
    filter_upwards [hlog.eventually_ge_atTop (Real.log Cmesh/(c₀/2))] with N hN
    exact (div_le_iff₀ (by positivity : 0<c₀/2)).mp hN |>.trans_eq (by ring)
  have hcut' : ∀ᶠ N : ℕ in atTop,Real.log Ccut≤(b/2)*Real.log (N:ℝ) := by
    filter_upwards [hlog.eventually_ge_atTop (Real.log Ccut/(b/2))] with N hN
    exact (div_le_iff₀ (by positivity : 0<b/2)).mp hN |>.trans_eq (by ring)
  have hlarge : ∀ᶠ N : ℕ in atTop, (j₀:ℝ)+1≤c*Real.log (N:ℝ) := by
    filter_upwards [hlog.eventually_ge_atTop (((j₀:ℝ)+1)/c)] with N hN
    exact (div_le_iff₀ hc).mp hN |>.trans_eq (by ring)
  filter_upwards [eventually_ge_atTop (2:ℕ),hm,hmesh',hcut',hlarge] with N hN hmN hmeshN hcutN hlargeN
  have hN1 : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have hlogN : 0<Real.log (N:ℝ) := Real.log_pos hN1
  let J := ⌊2*c*Real.log (N:ℝ)⌋₊
  have hfloor : 2*c*Real.log (N:ℝ)<(J:ℝ)+1 := Nat.lt_floor_add_one _
  have hJ : (J:ℝ)≤2*c*Real.log (N:ℝ) := Nat.floor_le (by positivity)
  have hJ0 : j₀≤J := by
    exact_mod_cast (show (j₀:ℝ)≤(J:ℝ) by linarith)
  have hcard : c*Real.log (N:ℝ)≤((J-j₀+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_sub hJ0,Nat.cast_one]
    linarith
  refine ⟨J,hJ0,hcard,?_⟩
  intro j hj
  have hjJ := (Finset.mem_Icc.mp hj).2
  have hprice : (j:ℝ)*Real.log q≤d*Real.log (N:ℝ) := by
    have H := mul_le_mul_of_nonneg_right ((by exact_mod_cast hjJ : (j:ℝ)≤(J:ℝ)).trans hJ) hℓ.le
    exact H.trans_eq (by rw [←hd_eq]; ring)
  let r := Real.exp (-(j:ℝ)*Real.log q)
  have hr : 0<r := Real.exp_pos _
  have hlogr : Real.log (1/r)=(j:ℝ)*Real.log q := by
    rw [one_div,Real.log_inv]; unfold r; rw [Real.log_exp]; ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [←Real.exp_log hmesh,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_right hd₁ hlogN.le
    linarith
  · have hρN := hρ N hN
    refine (mul_le_mul_of_nonneg_left hρN.2 hcut.le).trans ?_
    rw [Real.rpow_def_of_pos (by linarith : 0<(N:ℝ)),←Real.exp_log hcut,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_right hd₂ hlogN.le
    linarith
  · rw [hlogr]
    have H := mul_le_mul_of_nonneg_right (hαb N hN) (mul_nonneg (Nat.cast_nonneg j) hℓ.le)
    refine H.trans ?_
    have H' := mul_le_mul_of_nonneg_left hprice (div_nonneg hB.le hlogN.le)
    calc
      _≤ (B/Real.log (N:ℝ))*(d*Real.log (N:ℝ)) := H'
      _=B*d := by field_simp
      _≤1 := by have H'' := (le_div_iff₀ (by positivity : 0<2*B)).mp hd₃; nlinarith
  · rw [Real.rpow_def_of_pos hr]
    apply Real.exp_le_exp.mpr
    have hbd : (2-α N)*(d*Real.log (N:ℝ))≤1 := by
      have H := mul_le_mul_of_nonneg_right (hαb N hN) (mul_nonneg hd.le hlogN.le)
      calc
        _≤ (B/Real.log (N:ℝ))*(d*Real.log (N:ℝ)) := H
        _=B*d := by field_simp
        _≤1 := by have H' := (le_div_iff₀ (by positivity : 0<2*B)).mp hd₃; nlinarith
    have H := mul_le_mul_of_nonneg_left hprice (sub_nonneg.mpr (hα N hN).2)
    unfold r; rw [Real.log_exp]
    nlinarith

end RieszChaos.ProofsB
