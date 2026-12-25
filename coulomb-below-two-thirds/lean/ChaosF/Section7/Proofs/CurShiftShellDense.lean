module
public import ChaosF.Section7.Proofs.CurShiftShellMatrices

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

/-- Specialisation of the dense confidence estimate to the concrete
finite label type. The erasure operations are extensional. -/
theorem cur_star_test_sum_fin {N : ℕ} (S O : Finset (Fin N))
    (A B : Fin N→Fin N→ℝ) (hA : ∀ i j,0≤A i j) (hB : ∀ i j,0≤B i j)
    (D E : ℝ) (hD : 0≤D) (hE : 0≤E)
    (haRow : ∀ i,∑ j,A i j≤D) (haCol : ∀ j,∑ i,A i j≤D)
    (hbRow : ∀ i,∑ k,B i k≤E) (hbCol : ∀ k,∑ i,B i k≤E)
    (T : (Fin 3→Fin N)→ℝ) (m n : ℝ)
    (hT : ∀ t,t 0∈S\O→t 1∈(S\O).erase (t 0)→t 2∈(Finset.univ.erase (t 0)).erase (t 1)→
      T t=A (t 0) (t 1)*B (t 0) (t 2))
    (hG : ∀ w : (Fin 3→Fin N)→ℝ,(∀ t,0≤w t ∧ w t≤1)→∀ J : ℝ,0≤J→
        (∀ i,∑ t∈Finset.univ.filter (fun t : Fin 3→Fin N=>i∈Finset.univ.image t),w t*T t≤J) →
        (∑ t,w t*T t)≤m+n*J) :
    ∑ i∈S\O,∑ j∈(S\O).erase i,A i j*(∑ k∈(Finset.univ.erase i).erase j,B i k)≤m+n*(3*D*E) := by
  have ht (t : Fin 3→Fin N) (h0 : t 0∈S\O) (h1 : t 1∈(S\O).erase (t 0))
      (h2 : t 2∈(Finset.univ.erase (t 0)).erase (t 1)) : T t=A (t 0) (t 1)*B (t 0) (t 2) := hT t h0 h1 h2
  have H := cur_star_test_sum (V:=Fin N) S O A B hA hB D E hD hE haRow haCol hbRow hbCol T m n
    (fun t h0 h1 h2=>ht t (by simpa only [Finset.mem_sdiff] using h0)
      (by simpa only [Finset.mem_sdiff,Finset.mem_erase] using h1)
      (by simpa only [Finset.mem_erase,Finset.mem_univ,and_true] using h2))
    (fun w hw J hJ hrows=>hG w hw J hJ (fun i=>by
      have H := hrows i
      convert H using 1
      apply Finset.sum_congr (by ext t; simp)
      intros; rfl))
  convert H using 1
  apply Finset.sum_congr (by ext i; simp)
  intro i _
  apply Finset.sum_congr (by ext j; simp)
  intro j _
  congr 1
  apply Finset.sum_congr (by ext k; simp)
  intros; rfl

end ChaosF.Proofs
