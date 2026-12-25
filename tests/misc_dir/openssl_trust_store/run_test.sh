if [[ -z "${OPENSSL_TEST_FLAGS-}" ]]; then
  echo "Skipped: built without OpenSSL"
  exit 0
fi
# The test includes the sources of `runtime/openssl/trust_store/`.
run $CXX -std=c++20 -I"$SRC_DIR" openssl_trust_store.cpp $OPENSSL_TEST_FLAGS -o openssl_trust_store.produced
run ./openssl_trust_store.produced
