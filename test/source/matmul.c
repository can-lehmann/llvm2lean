void matmul_float(const float* a, const float* b, float* c, unsigned long n) {
  for (unsigned long i = 0; i < n; i++) {
    for (unsigned long j = 0; j < n; j++) {
      float sum = 0.0f;
      for (unsigned long k = 0; k < n; k++) {
        sum += a[i * n + k] * b[k * n + j];
      }
      c[i * n + j] = sum;
    }
  }
}

void matmul_double(const double* a, const double* b, double* c, unsigned long n) {
  for (unsigned long i = 0; i < n; i++) {
    for (unsigned long j = 0; j < n; j++) {
      double sum = 0.0;
      for (unsigned long k = 0; k < n; k++) {
        sum += a[i * n + k] * b[k * n + j];
      }
      c[i * n + j] = sum;
    }
  }
}
