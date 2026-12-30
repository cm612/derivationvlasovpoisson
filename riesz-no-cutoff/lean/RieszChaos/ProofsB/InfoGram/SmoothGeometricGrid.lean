module

public import RieszChaos.ProofsB.InfoGram.SmoothGeometricTail
public import RieszChaos.ProofsB.Dense.LocalGridConstruction

/-! # A single supported smooth grid with eventual all-N mesh coverage -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped Topology

private theorem geo_shift_dependent_extend {E : ℕ → Type*} [∀ j, Zero (E j)]
    (n : ℕ) (p : ∀ j, E (j+n)) : ∃ q : ∀ j, E j, ∀ j, q (j+n) = p j := by
  let q (l : ℕ) : E l := if hl : n≤l then
    cast (congrArg E (Nat.sub_add_cancel hl)) (p (l-n))
    else 0
  refine ⟨q, fun j => ?_⟩
  dsimp only [q]
  rw [dif_pos (by omega : n≤j+n)]
  have hcast (i j : ℕ) (H : i=j) :
      cast (congrArg (fun i=>E (i+n)) H) (p i)=p j := by cases H; rfl
  exact hcast ((j+n)-n) j (Nat.add_sub_cancel_right j n)

private theorem geo_tail_membership_shift {E : ℕ → Type*} [∀ j, Zero (E j)]
    (f : ∀ j, E j → CbSmoothProfile) (n : ℕ) (V : Set CbSmoothProfile)
    (hV : ∀ p : ∀ j, E j, (∑' j,f (j+n) (p (j+n))) ∈ V)
    (p : ∀ j, E (j+n)) : (∑' j,f (j+n) (p j)) ∈ V := by
  obtain ⟨q,hq⟩ := geo_shift_dependent_extend n p
  have he : (∑' j, f (j+n) (q (j+n))) = ∑' j, f (j+n) (p j) :=
    tsum_congr fun j => congrArg (f (j+n)) (hq j)
  rw [← he]
  exact hV q

private theorem grid_square_le_two_pow (j : ℕ) : (j+1)^2 ≤ 2^(j+3) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    by_cases hj : j<2
    · interval_cases j <;> norm_num
    · have hsq : (j+2)^2 ≤ 2*(j+1)^2 := by
        have hJ : 2≤j := by omega
        nlinarith [Nat.mul_le_mul_left j hJ]
      change (j+2)^2 ≤ 2^(j+3+1)
      exact hsq.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (by rw [Nat.mul_comm 2 _,←pow_succ]))

set_option maxHeartbeats 1150000 in
theorem fixed_smooth_geometric_grid {A R : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    (hu : u∈profileOA A) (hV₀ : IsOpen V₀) (h0 : (0:CbSmoothProfile)∈V₀) :
    ∃ G : DenseLocalGridConstruction A R u V₀ id (fun _=>1) 31,
      ∀ᶠ N : ℕ in atTop,∃ j, (G.m j:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) ∧
        (N:ℝ)^(-(1:ℝ)/100) ≤ G.a j ∧ ((1:ℝ)/40000)*fixedLN N ≤ Real.log (G.m j:ℝ) := by
  obtain ⟨V,hV,hz,hsub,hstay⟩ := exists_open_perturbation_neighbourhood hu hV₀ h0
  let m (j : ℕ) := (2^(2^(j+4):ℕ):ℕ)
  let a (j : ℕ) := (m j:ℝ)^(-(31+((j+4:ℕ):ℝ)+1))
  let Q (j : ℕ) : ℕ := 20000+100*(j+36)
  let s (j : ℕ) := (m j)^(Q j)
  have hm (j : ℕ) : 2≤m j := by
    dsimp [m]
    exact (show 2^1 ≤ 2^(2^(j+4):ℕ) from Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow (j+4) 2 (by norm_num)))
  have ha j : 0<a j := by
    have hh : 0<(m j:ℝ) := by exact_mod_cast (show 0<m j from zero_lt_two.trans_le (hm j))
    unfold a
    positivity
  have hSmall (j : ℕ) : a j ≤ (m j:ℝ)^(-(31+(j:ℝ))) := by
    unfold a
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤m j by have := hm j; omega))
    push_cast
    linarith
  have hsM : StrictMono m := by
    intro j k hjk
    apply Nat.pow_lt_pow_right (by norm_num)
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hQ (j : ℕ) : 10000≤Q j := by
    dsimp [Q]
    omega
  have hs : StrictMono s := by
    intro j k hjk
    dsimp only [s]
    exact (Nat.pow_lt_pow_left (hsM hjk) (by have := hQ j; omega)).trans_le
      (Nat.pow_le_pow_right (zero_lt_two.trans_le (hm k)) (by dsimp [Q]; omega))
  have hs₂ (j : ℕ) : 2≤s j := (hm j).trans (by
    unfold s
    exact (pow_one (m j)).symm.le.trans (Nat.pow_le_pow_right (zero_lt_two.trans_le (hm j))
      (by have := hQ j; omega)))
  have hlog (j : ℕ) : Real.log (m j:ℝ)=((2^(j+4):ℕ):ℝ)*Real.log 2 := by
    simp only [m,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hlogs (j : ℕ) : Real.log (s j:ℝ)=(Q j:ℝ)*Real.log (m j:ℝ) := by
    simp only [s,Nat.cast_pow,Real.log_pow]
  obtain ⟨n,hn⟩ := (dense_grid_series_small_tail R m hm a (fun j=>(ha j).le)
    (by norm_num : (0:ℝ)≤31) hSmall hV hz).exists
  let m' (j : ℕ) := m (j+n)
  let a' (j : ℕ) := a (j+n)
  let s' (j : ℕ) := s (j+n)
  have hm' j : 2≤m' j := hm (j+n)
  have ha' j : 0<a' j := ha (j+n)
  have hSm' j : a' j≤(m' j:ℝ)^(-(31+(j:ℝ)+1)) := by
    unfold a' a m'
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤m' j by have := hm' j; omega))
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have haSer j : a' j≤(m' j:ℝ)^(-(31+(j:ℝ))) := (hSm' j).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤m' j by have := hm' j; omega)) (by linarith))
  let P := denseGridSeries R m' hm' a'
  have hP (p : DenseGridParams R m') : P p∈V := by
    let E (j : ℕ) := ParameterSpace (Fintype.card {x // x∈tbCentres R (m j)})
    let f (j : ℕ) (v : E j) := denseClippedGridBlock R (m j) (by have := hm j; omega) (a j) v
    have hn' : ∀ q : ∀ j,E j,(∑' j,f (j+n) (q (j+n)))∈V := hn
    change (∑' j,f (j+n) (p j))∈V
    exact geo_tail_membership_shift f n V hn' p
  have hMesh (j : ℕ) : (m' j:ℝ) ≤ (s' j:ℝ)^((1:ℝ)/10000) ∧
      (s' j:ℝ)^(-(1:ℝ)/100) ≤ a' j ∧ Real.log (m' j:ℝ)≤denseRN id (s' j)/6 ∧
      ((j:ℝ)+1)^2*1≤Real.log (m' j:ℝ) := by
    let l := j+n
    have hQ' : (10000:ℝ) ≤ Q l := by exact_mod_cast hQ l
    have hLogM : 0≤Real.log (m l:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤m l by have := hm l; omega))
    have hMp : 0<(m l:ℝ) := by exact_mod_cast (show 0<m l by have := hm l; omega)
    have hSp : 0<(s l:ℝ) := by exact_mod_cast (show 0<s l by have := hs₂ l; omega)
    change (m l:ℝ) ≤ (s l:ℝ)^((1:ℝ)/10000) ∧ (s l:ℝ)^(-(1:ℝ)/100) ≤ a l ∧
      Real.log (m l:ℝ)≤denseRN id (s l)/6 ∧ ((j:ℝ)+1)^2*1≤Real.log (m l:ℝ)
    refine ⟨?_,?_,?_,?_⟩
    · rw [Real.rpow_def_of_pos hSp,←Real.exp_log hMp,Real.exp_le_exp,hlogs]
      nlinarith [mul_le_mul_of_nonneg_right hQ' hLogM]
    · unfold a
      apply infoGram_posterior_width (by have := hs₂ l; omega) (hm l) (by positivity)
      rw [hlogs]
      have hq : 100*(31+((l+4:ℕ):ℝ)+1) ≤ (Q l:ℝ) := by dsimp [Q]; push_cast; linarith
      nlinarith [mul_le_mul_of_nonneg_right hq hLogM]
    · simp only [denseRN,id_eq,sub_self,max_eq_left zero_le_one,div_one,hlogs]
      nlinarith [mul_le_mul_of_nonneg_right hQ' hLogM]
    · rw [hlog,mul_one]
      have hlog₂ : (1:ℝ)/2 ≤ Real.log 2 := by
        have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
        norm_num at h
        linarith
      have hsq : ((j:ℝ)+1)^2 ≤ ((2^(l+3):ℕ):ℝ) := by
        exact_mod_cast (grid_square_le_two_pow j).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hPow : ((2^(l+4):ℕ):ℝ) = 2*((2^(l+3):ℕ):ℝ) := by
        rw [show l+4=l+3+1 by omega,pow_succ,Nat.cast_mul]
        push_cast
        ring
      rw [hPow]
      nlinarith [mul_le_mul_of_nonneg_left hlog₂ (show 0≤((2^(l+3):ℕ):ℝ) by positivity)]
  let G : DenseLocalGridConstruction A R u V₀ id (fun _=>1) 31 :=
    ⟨V,hV,hz,hsub,hstay,s',hs.comp (strictMono_nat_of_lt_succ (by intro j; omega)),
      m',hm',a',ha',hSm',P,rfl,
      dense_grid_series_continuous R m' hm' a' (fun j=>(ha' j).le) (by norm_num) haSer,
      hP,fun j=>⟨hs₂ (j+n),le_rfl,le_rfl⟩,hMesh⟩
  refine ⟨G,?_⟩
  have hTail := infoGram_geometric_smooth_mesh_tail ((1:ℝ)/10000) 31 (by norm_num)
    le_rfl (by norm_num) (by norm_num) (n+4)
  filter_upwards [hTail] with N hN
  obtain ⟨l,hl,h₁,h₂,h₃⟩ := hN
  let j := l-(n+4)
  have hIdx : j+n+4=l := by dsimp [j]; omega
  have hmEq : G.m j=(2^(2^l:ℕ):ℕ) := by
    change m (j+n)=_
    unfold m
    rw [hIdx]
  have haEq : G.a j=((2^(2^l:ℕ):ℕ):ℝ)^(-(31+(l:ℝ)+1)) := by
    change a (j+n)=_
    unfold a m
    rw [hIdx]
  exact ⟨j,hmEq.symm ▸ h₁,haEq.symm ▸ h₂,hmEq.symm ▸ (show (1:ℝ)/40000*fixedLN N ≤ _ from by norm_num at h₃ ⊢; exact h₃)⟩

end RieszChaos.ProofsB
