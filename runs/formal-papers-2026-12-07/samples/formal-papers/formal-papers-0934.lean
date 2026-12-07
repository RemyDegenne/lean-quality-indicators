namespace Papers.arxiv_1410_5197

open Ordinal Cardinal Set FirstOrder

universe u v w m

public section

theorem ordPoly_zero (c : ℕ → ℕ) : ordPoly.{u} c 0 = (c 0 : Ordinal.{u}) := by rfl

end
end Papers.arxiv_1410_5197
