public section

namespace NumberTheory

namespace ConsecutiveCubicOrder

variable {x : ℤ}

theorem fundUnitInv_mul_fundUnit (x : ℤ) : fundUnitInv x * fundUnit x = 1 := by
  rw [mul_comm, fundUnit_mul_fundUnitInv]

end ConsecutiveCubicOrder
end NumberTheory
end
