/* Portable C99 structured little-endian ABI host for Crust bounded count module.
 *
 * Wire format (fixed little-endian, no pointers, no host identity trust):
 *   Request  (32 bytes): magic[4]="CRST" | u16 version=1 | u16 opcode | u64 a | u64 b | u64 c
 *   Response (24 bytes): magic[4]="CRST" | u16 version=1 | u16 status | u64 value | u64 flags
 *
 * Opcodes:
 *   1 = remaining_records(expected=a, observed=b)   (c must be 0)
 *   2 = batch_complete(expected=a, observed=b)      (c must be 0)
 *   3 = count_agrees(total=a, left=b, right=c)      (fails closed on u64 overflow of b+c)
 *
 * Status codes:
 *   0 = ABI_OK
 *   1 = ABI_ERR_BAD_MAGIC
 *   2 = ABI_ERR_BAD_VERSION
 *   3 = ABI_ERR_UNSUPPORTED_OP
 *   4 = ABI_ERR_BAD_LENGTH
 *   5 = ABI_ERR_DOMAIN_OR_OVERFLOW
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define ABI_REQ_LEN 32
#define ABI_RES_LEN 24
#define ABI_VERSION 1

#define ABI_OP_REMAINING 1
#define ABI_OP_COMPLETE  2
#define ABI_OP_AGREES    3

#define ABI_OK                     0
#define ABI_ERR_BAD_MAGIC          1
#define ABI_ERR_BAD_VERSION        2
#define ABI_ERR_UNSUPPORTED_OP     3
#define ABI_ERR_BAD_LENGTH         4
#define ABI_ERR_DOMAIN_OR_OVERFLOW 5

static uint16_t rd_u16_le(const uint8_t *p) {
    return (uint16_t)p[0] | ((uint16_t)p[1] << 8);
}

static uint64_t rd_u64_le(const uint8_t *p) {
    uint64_t v = 0;
    for (int i = 7; i >= 0; --i) {
        v = (v << 8) | (uint64_t)p[i];
    }
    return v;
}

static void wr_u16_le(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & 0xFFU);
    p[1] = (uint8_t)((v >> 8) & 0xFFU);
}

static void wr_u64_le(uint8_t *p, uint64_t v) {
    for (int i = 0; i < 8; ++i) {
        p[i] = (uint8_t)((v >> (8 * i)) & 0xFFU);
    }
}

static void write_response(uint16_t status, uint64_t value, uint64_t flags) {
    uint8_t out[ABI_RES_LEN];
    memcpy(out, "CRST", 4);
    wr_u16_le(out + 4, ABI_VERSION);
    wr_u16_le(out + 6, status);
    wr_u64_le(out + 8, value);
    wr_u64_le(out + 16, flags);
    (void)fwrite(out, 1, ABI_RES_LEN, stdout);
}

int main(void) {
    uint8_t buf[ABI_REQ_LEN + 1];
    size_t n = fread(buf, 1, sizeof(buf), stdin);
    if (n != ABI_REQ_LEN) {
        write_response(ABI_ERR_BAD_LENGTH, (uint64_t)n, 0);
        return 2;
    }
    if (memcmp(buf, "CRST", 4) != 0) {
        write_response(ABI_ERR_BAD_MAGIC, 0, 0);
        return 2;
    }
    uint16_t version = rd_u16_le(buf + 4);
    if (version != ABI_VERSION) {
        write_response(ABI_ERR_BAD_VERSION, (uint64_t)version, 0);
        return 2;
    }
    uint16_t opcode = rd_u16_le(buf + 6);
    uint64_t a = rd_u64_le(buf + 8);
    uint64_t b = rd_u64_le(buf + 16);
    uint64_t c = rd_u64_le(buf + 24);

    if (opcode == ABI_OP_REMAINING) {
        if (c != 0) {
            write_response(ABI_ERR_DOMAIN_OR_OVERFLOW, 0, 1);
            return 2;
        }
        uint64_t rem = (a > b) ? (a - b) : 0;
        write_response(ABI_OK, rem, 0);
        return 0;
    }
    if (opcode == ABI_OP_COMPLETE) {
        if (c != 0) {
            write_response(ABI_ERR_DOMAIN_OR_OVERFLOW, 0, 1);
            return 2;
        }
        uint64_t done = (a == b) ? 1 : 0;
        write_response(ABI_OK, done, 0);
        return 0;
    }
    if (opcode == ABI_OP_AGREES) {
        if (b > UINT64_MAX - c) {
            write_response(ABI_ERR_DOMAIN_OR_OVERFLOW, 0, 2);
            return 2;
        }
        uint64_t agrees = ((b + c) == a) ? 1 : 0;
        write_response(ABI_OK, agrees, 0);
        return 0;
    }

    write_response(ABI_ERR_UNSUPPORTED_OP, (uint64_t)opcode, 0);
    return 2;
}
