public section

namespace PadicInt

section MoritaGammaCongruence

theorem moritaGamma_add_mul_prime_modEq_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x c : ℤ_[p]) :
    (p : ℤ_[p]) ^ 2 ∣
      moritaGamma (x + c * (p : ℤ_[p])) - moritaGamma x -
        c * (moritaGamma (x + (p : ℤ_[p])) - moritaGamma x) := by
  have hp : p.Prime := Fact.out
  let n : ℕ := x.appr 2
  let k : ℕ := c.appr 2
  have hx : (p : ℤ_[p]) ^ 2 ∣ x - (n : ℤ_[p]) := dvd_sub_appr x 2
  have hc : (p : ℤ_[p]) ^ 2 ∣ c - (k : ℤ_[p]) := dvd_sub_appr c 2
  have h1 : (p : ℤ_[p]) ^ 2 ∣
      moritaGamma (x + c * (p : ℤ_[p])) - moritaGamma ((n + k * p : ℕ) : ℤ_[p]) := by
    refine pow_dvd_moritaGamma_sub hp2 ?_
    rw [show x + c * (p : ℤ_[p]) - ((n + k * p : ℕ) : ℤ_[p]) =
        (x - (n : ℤ_[p])) + (c - (k : ℤ_[p])) * (p : ℤ_[p]) by push_cast; ring]
    exact dvd_add hx (dvd_mul_of_dvd_left hc _)
  have h2 : (p : ℤ_[p]) ^ 2 ∣ moritaGamma x - moritaGamma (n : ℤ_[p]) :=
    pow_dvd_moritaGamma_sub hp2 hx
  have h3 : (p : ℤ_[p]) ^ 2 ∣
      moritaGamma (x + (p : ℤ_[p])) - moritaGamma ((n + p : ℕ) : ℤ_[p]) := by
    refine pow_dvd_moritaGamma_sub hp2 ?_
    rw [show x + (p : ℤ_[p]) - ((n + p : ℕ) : ℤ_[p]) = x - (n : ℤ_[p]) by push_cast; ring]
    exact hx
  have hnat : (p : ℤ_[p]) ^ 2 ∣
      moritaGamma ((n + k * p : ℕ) : ℤ_[p]) - moritaGamma (n : ℤ_[p]) -
        (k : ℤ_[p]) * (moritaGamma ((n + p : ℕ) : ℤ_[p]) - moritaGamma (n : ℤ_[p])) := by
    have hz := (pow_p_dvd_int_iff (p := p) 2 _).mpr (moritaSeq_add_mul_prime_modEq_sq hp hp2 n k)
    simpa only [moritaGamma_natCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hz
  have hid :
      moritaGamma (x + c * (p : ℤ_[p])) - moritaGamma x -
          c * (moritaGamma (x + (p : ℤ_[p])) - moritaGamma x) =
        (moritaGamma (x + c * (p : ℤ_[p])) - moritaGamma ((n + k * p : ℕ) : ℤ_[p])) -
          (moritaGamma x - moritaGamma (n : ℤ_[p])) -
          (c - (k : ℤ_[p])) * (moritaGamma (x + (p : ℤ_[p])) - moritaGamma x) -
          (k : ℤ_[p]) *
            ((moritaGamma (x + (p : ℤ_[p])) - moritaGamma ((n + p : ℕ) : ℤ_[p])) -
              (moritaGamma x - moritaGamma (n : ℤ_[p]))) +
          (moritaGamma ((n + k * p : ℕ) : ℤ_[p]) - moritaGamma (n : ℤ_[p]) -
            (k : ℤ_[p]) * (moritaGamma ((n + p : ℕ) : ℤ_[p]) - moritaGamma (n : ℤ_[p]))) := by
    ring
  rw [hid]
  exact dvd_add
    (dvd_sub (dvd_sub (dvd_sub h1 h2) (dvd_mul_of_dvd_left hc _))
      (dvd_mul_of_dvd_right (dvd_sub h3 h2) _))
    hnat

end MoritaGammaCongruence
end PadicInt
end
